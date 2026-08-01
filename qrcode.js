/* Verified byte-mode QR encoder (versions 1-10, ECC L/M/Q/H). Pure JS, offline.
   Ported 1:1 from qrgen.py which is validated against published RS/format reference vectors. */
(function(global){
  // GF(256), primitive 0x11d
  var EXP=new Array(512), LOG=new Array(256), x=1;
  for(var i=0;i<255;i++){EXP[i]=x;LOG[x]=i;x<<=1;if(x&0x100)x^=0x11d;}
  for(i=255;i<512;i++)EXP[i]=EXP[i-255];
  function gmul(a,b){return (a===0||b===0)?0:EXP[LOG[a]+LOG[b]];}
  function rsGen(n){var g=[1];for(var i=0;i<n;i++){var g2=new Array(g.length+1).fill(0);
    for(var j=0;j<g.length;j++){g2[j]^=gmul(g[j],1);g2[j+1]^=gmul(g[j],EXP[i]);}g=g2;}return g;}
  function rsEcc(data,n){var gen=rsGen(n),res=new Array(n).fill(0);
    for(var k=0;k<data.length;k++){var factor=data[k]^res[0];res=res.slice(1);res.push(0);
      if(factor!==0)for(var i=0;i<n;i++)res[i]^=gmul(gen[i+1],factor);}return res;}
  var ECB={
   1:{L:[7,[[1,19]]],M:[10,[[1,16]]],Q:[13,[[1,13]]],H:[17,[[1,9]]]},
   2:{L:[10,[[1,34]]],M:[16,[[1,28]]],Q:[22,[[1,22]]],H:[28,[[1,16]]]},
   3:{L:[15,[[1,55]]],M:[26,[[1,44]]],Q:[18,[[2,17]]],H:[22,[[2,13]]]},
   4:{L:[20,[[1,80]]],M:[18,[[2,32]]],Q:[26,[[2,24]]],H:[16,[[4,9]]]},
   5:{L:[26,[[1,108]]],M:[24,[[2,43]]],Q:[18,[[2,15],[2,16]]],H:[22,[[2,11],[2,12]]]},
   6:{L:[18,[[2,68]]],M:[16,[[4,27]]],Q:[24,[[4,19]]],H:[28,[[4,15]]]},
   7:{L:[20,[[2,78]]],M:[18,[[4,31]]],Q:[18,[[2,14],[4,15]]],H:[26,[[4,13],[1,14]]]},
   8:{L:[24,[[2,97]]],M:[22,[[2,38],[2,39]]],Q:[22,[[4,18],[2,19]]],H:[26,[[4,14],[2,15]]]},
   9:{L:[30,[[2,116]]],M:[22,[[3,36],[2,37]]],Q:[20,[[4,16],[4,17]]],H:[24,[[4,12],[4,13]]]},
   10:{L:[18,[[2,68],[2,69]]],M:[26,[[4,43],[1,44]]],Q:[24,[[6,19],[2,20]]],H:[28,[[6,15],[2,16]]]}
  };
  var ALIGN={1:[],2:[6,18],3:[6,22],4:[6,26],5:[6,30],6:[6,34],7:[6,22,38],8:[6,24,42],9:[6,26,46],10:[6,28,50]};
  var LVL={L:0b01,M:0b00,Q:0b11,H:0b10};
  function dataCw(v,l){var g=ECB[v][l][1],s=0;g.forEach(function(x){s+=x[0]*x[1];});return s;}
  function chooseVer(nb,l){for(var v=1;v<=10;v++){var cci=v<=9?8:16;if(4+cci+8*nb<=dataCw(v,l)*8)return v;}throw new Error("too long");}
  function bitstream(bytes,v,l){var cci=v<=9?8:16,bits=[];
    function put(val,n){for(var i=n-1;i>=0;i--)bits.push((val>>i)&1);}
    put(0b0100,4);put(bytes.length,cci);for(var i=0;i<bytes.length;i++)put(bytes[i],8);
    var total=dataCw(v,l)*8,t=Math.min(4,total-bits.length);for(i=0;i<t;i++)bits.push(0);
    while(bits.length%8)bits.push(0);var pads=[0xEC,0x11],p=0;
    while(bits.length<total){put(pads[p%2],8);p++;}
    var cw=[];for(i=0;i<bits.length;i+=8){var b=0;for(var j=0;j<8;j++)b=(b<<1)|bits[i+j];cw.push(b);}return cw;}
  function structure(cw,v,l){var ecc=ECB[v][l][0],groups=ECB[v][l][1],blocks=[],idx=0;
    groups.forEach(function(g){for(var b=0;b<g[0];b++){var dat=cw.slice(idx,idx+g[1]);idx+=g[1];blocks.push([dat,rsEcc(dat,ecc)]);}});
    var seq=[],maxd=0,maxe=0;blocks.forEach(function(b){maxd=Math.max(maxd,b[0].length);maxe=Math.max(maxe,b[1].length);});
    for(var i=0;i<maxd;i++)blocks.forEach(function(b){if(i<b[0].length)seq.push(b[0][i]);});
    for(i=0;i<maxe;i++)blocks.forEach(function(b){if(i<b[1].length)seq.push(b[1][i]);});return seq;}
  function bchFormat(fmt){var g=0x537,d=fmt<<10;for(var i=14;i>=10;i--)if((d>>i)&1)d^=g<<(i-10);return ((fmt<<10)|d)^0x5412;}
  function bchVersion(ver){var g=0x1f25,d=ver<<12;for(var i=17;i>=12;i--)if((d>>i)&1)d^=g<<(i-12);return (ver<<12)|d;}
  function maskFn(m,r,c){switch(m){case 0:return (r+c)%2===0;case 1:return r%2===0;case 2:return c%3===0;
    case 3:return (r+c)%3===0;case 4:return (Math.floor(r/2)+Math.floor(c/3))%2===0;
    case 5:return ((r*c)%2)+((r*c)%3)===0;case 6:return (((r*c)%2)+((r*c)%3))%2===0;case 7:return (((r+c)%2)+((r*c)%3))%2===0;}}
  function buildMatrix(v,l,codewords,mask){
    var size=17+4*v,m=[],res=[],r,c;
    for(r=0;r<size;r++){m.push(new Array(size).fill(null));res.push(new Array(size).fill(false));}
    function finder(fr,fc){for(var dr=-1;dr<8;dr++)for(var dc=-1;dc<8;dc++){var rr=fr+dr,cc=fc+dc;
      if(rr>=0&&rr<size&&cc>=0&&cc<size){var inb=(dr>=0&&dr<7&&dc>=0&&dc<7);
        if(inb){m[rr][cc]=(dr===0||dr===6||dc===0||dc===6||(dr>=2&&dr<=4&&dc>=2&&dc<=4))?1:0;}else{m[rr][cc]=0;}res[rr][cc]=true;}}}
    finder(0,0);finder(0,size-7);finder(size-7,0);
    for(var i=0;i<size;i++){if(m[6][i]===null){m[6][i]=(i%2===0)?1:0;res[6][i]=true;}if(m[i][6]===null){m[i][6]=(i%2===0)?1:0;res[i][6]=true;}}
    var ap=ALIGN[v];
    ap.forEach(function(rr){ap.forEach(function(cc){
      if((rr<8&&cc<8)||(rr<8&&cc>size-9)||(rr>size-9&&cc<8))return;
      for(var dr=-2;dr<=2;dr++)for(var dc=-2;dc<=2;dc++){var val=(Math.abs(dr)===2||Math.abs(dc)===2||(dr===0&&dc===0))?1:0;m[rr+dr][cc+dc]=val;res[rr+dr][cc+dc]=true;}});});
    m[size-8][8]=1;res[size-8][8]=true;
    for(i=0;i<9;i++){[[8,i],[i,8]].forEach(function(p){var rr=p[0],cc=p[1];if(rr>=0&&rr<size&&cc>=0&&cc<size&&!res[rr][cc]){res[rr][cc]=true;m[rr][cc]=0;}});}
    for(i=0;i<8;i++){var rr=size-1-i;if(!res[rr][8]){res[rr][8]=true;m[rr][8]=0;}var cc=size-1-i;if(!res[8][cc]){res[8][cc]=true;m[8][cc]=0;}}
    if(v>=7){for(i=0;i<6;i++)for(var j=0;j<3;j++){res[size-11+j][i]=true;m[size-11+j][i]=0;res[i][size-11+j]=true;m[i][size-11+j]=0;}}
    var bits=[];codewords.forEach(function(cwv){for(i=7;i>=0;i--)bits.push((cwv>>i)&1);});
    var bi=0,col=size-1,up=true;
    while(col>0){if(col===6)col-=1;var rng=[];if(up){for(r=size-1;r>=0;r--)rng.push(r);}else{for(r=0;r<size;r++)rng.push(r);}
      for(var ri=0;ri<rng.length;ri++){r=rng[ri];var cols=[col,col-1];for(var ci=0;ci<2;ci++){c=cols[ci];
        if(!res[r][c]&&m[r][c]===null){var vbit=bi<bits.length?bits[bi]:0;bi++;if(maskFn(mask,r,c))vbit^=1;m[r][c]=vbit;}}}
      up=!up;col-=2;}
    return {m:m,size:size};
  }
  function placeFormat(m,size,l,mask){var fmt=(LVL[l]<<3)|mask,d=bchFormat(fmt),g=function(i){return (d>>i)&1;},i;
    for(i=0;i<6;i++)m[8][i]=g(i);m[8][7]=g(6);m[8][8]=g(7);m[7][8]=g(8);
    for(i=9;i<15;i++)m[14-i][8]=g(i);
    for(i=0;i<8;i++)m[size-1-i][8]=g(i);for(i=8;i<15;i++)m[8][size-15+i]=g(i);m[size-8][8]=1;}
  function placeVersion(m,size,v){if(v<7)return;var d=bchVersion(v);for(var i=0;i<18;i++){var b=(d>>i)&1,a=size-11+i%3,bb=Math.floor(i/3);m[a][bb]=b;m[bb][a]=b;}}
  function penalty(m,size){size=m.length;let score=0;
    function lines(){const L=[];for(let r=0;r<size;r++)L.push(m[r].slice());for(let c=0;c<size;c++){const col=[];for(let r=0;r<size;r++)col.push(m[r][c]);L.push(col);}return L;}
    lines().forEach(function(line){let run=1;for(let i=1;i<size;i++){if(line[i]===line[i-1])run++;else{if(run>=5)score+=3+(run-5);run=1;}}if(run>=5)score+=3+(run-5);});
    for(let r=0;r<size-1;r++)for(let c=0;c<size-1;c++)if(m[r][c]===m[r][c+1]&&m[r][c]===m[r+1][c]&&m[r][c]===m[r+1][c+1])score+=3;
    const p1=[1,0,1,1,1,0,1,0,0,0,0],p2=[0,0,0,0,1,0,1,1,1,0,1];
    lines().forEach(function(line){for(let i=0;i<size-10;i++){let e1=true,e2=true;for(let k=0;k<11;k++){if(line[i+k]!==p1[k])e1=false;if(line[i+k]!==p2[k])e2=false;}if(e1||e2)score+=40;}});
    let dark=0;for(let r=0;r<size;r++)for(let c=0;c<size;c++)if(m[r][c])dark++;const ratio=Math.floor(dark*100/(size*size));score+=Math.floor(Math.abs(ratio-50)/5)*10;return score;}
  // ---- decoder (independent self-check) ----
  function funcMap(size,ver){var F=[],i,j;for(i=0;i<size;i++)F.push(new Array(size).fill(false));
    function rect(r,c,h,w){for(var a=r;a<r+h;a++)for(var b=c;b<c+w;b++)if(a>=0&&a<size&&b>=0&&b<size)F[a][b]=true;}
    rect(0,0,8,8);rect(0,size-8,8,8);rect(size-8,0,8,8);
    for(i=0;i<size;i++){F[6][i]=true;F[i][6]=true;}
    var ap=ALIGN[ver];ap.forEach(function(r){ap.forEach(function(c){if((r<8&&c<8)||(r<8&&c>size-9)||(r>size-9&&c<8))return;rect(r-2,c-2,5,5);});});
    F[size-8][8]=true;for(i=0;i<9;i++){F[8][i]=true;F[i][8]=true;}for(i=0;i<8;i++){F[size-1-i][8]=true;F[8][size-1-i]=true;}
    if(ver>=7){for(i=0;i<6;i++)for(j=0;j<3;j++){F[size-11+j][i]=true;F[i][size-11+j]=true;}}return F;}
  var FORMATS={};for(var _f=0;_f<32;_f++)FORMATS[bchFormat(_f)]=_f;
  function readFormatBits(mat){var seq=[mat[8][0],mat[8][1],mat[8][2],mat[8][3],mat[8][4],mat[8][5],mat[8][7],mat[8][8],mat[7][8],mat[5][8],mat[4][8],mat[3][8],mat[2][8],mat[1][8],mat[0][8]];
    var val=0;for(var i=0;i<15;i++)val|=(seq[i]&1)<<i;var best=null;
    for(var fv in FORMATS){var d=0,x=(fv^val);while(x){d+=x&1;x>>>=1;}if(best===null||d<best.d)best={d:d,fmt:FORMATS[fv]};}
    return {level:{1:'L',0:'M',3:'Q',2:'H'}[best.fmt>>3],mask:best.fmt&7,dist:best.d};}
  function decodeMatrix(mat){var size=mat.length,ver=(size-17)/4,f=readFormatBits(mat),level=f.level,mask=f.mask,F=funcMap(size,ver);
    var order=[],col=size-1,up=true,r,c,i,j;
    while(col>0){if(col===6)col-=1;var rng=[];if(up){for(r=size-1;r>=0;r--)rng.push(r);}else{for(r=0;r<size;r++)rng.push(r);}
      for(var ri=0;ri<rng.length;ri++){r=rng[ri];var cs=[col,col-1];for(var ci=0;ci<2;ci++){c=cs[ci];if(!F[r][c])order.push([r,c]);}}up=!up;col-=2;}
    var bits=[];order.forEach(function(p){var b=mat[p[0]][p[1]]&1;if(maskFn(mask,p[0],p[1]))b^=1;bits.push(b);});
    var cw=[];for(i=0;i+8<=bits.length;i+=8){var b=0;for(j=0;j<8;j++)b=(b<<1)|bits[i+j];cw.push(b);}
    var ecc=ECB[ver][level][0],groups=ECB[ver][level][1],dlens=[];groups.forEach(function(g){for(var k=0;k<g[0];k++)dlens.push(g[1]);});
    var nb=dlens.length,total=dlens.reduce(function(a,b){return a+b;},0),dp=cw.slice(0,total),ep=cw.slice(total,total+ecc*nb);
    var bd=[],be=[];for(i=0;i<nb;i++){bd.push([]);be.push([]);}var idx=0,maxd=Math.max.apply(null,dlens);
    for(i=0;i<maxd;i++)for(var b2=0;b2<nb;b2++){if(i<dlens[b2]){bd[b2].push(dp[idx]);idx++;}}
    idx=0;for(i=0;i<ecc;i++)for(b2=0;b2<nb;b2++){be[b2].push(ep[idx]);idx++;}
    function synd(bl){for(var jj=0;jj<ecc;jj++){var acc=0;for(var k=0;k<bl.length;k++)acc=gmul(acc,EXP[jj])^bl[k];if(acc!==0)return false;}return true;}
    var allz=true;for(i=0;i<nb;i++)if(!synd(bd[i].concat(be[i])))allz=false;
    var dc=[];for(i=0;i<nb;i++)dc=dc.concat(bd[i]);var s='';dc.forEach(function(x){s+=('0000000'+x.toString(2)).slice(-8);});
    var cci=ver<=9?8:16,cnt=parseInt(s.substr(4,cci),2),p=4+cci,by=[];for(i=0;i<cnt;i++)by.push(parseInt(s.substr(p+i*8,8),2));
    var text=null;try{text=new TextDecoder().decode(new Uint8Array(by));}catch(e){}
    return {version:ver,level:level,mask:mask,fmtHamming:f.dist,syndromesZero:allz,text:text,ok:allz&&s.substr(0,4)==='0100'};}
  function generate(url,level){level=level||'H';
    var bytes=Array.from(new TextEncoder().encode(url)),v=chooseVer(bytes.length,level);
    var seq=structure(bitstream(bytes,v,level),v,level),best=null;
    for(var mask=0;mask<8;mask++){var bm=buildMatrix(v,level,seq,mask);placeFormat(bm.m,bm.size,level,mask);placeVersion(bm.m,bm.size,v);
      var p=penalty(bm.m,bm.size);if(best===null||p<best.p)best={p:p,m:bm.m,size:bm.size,mask:mask};}
    var out=[];for(var r=0;r<best.size;r++){out.push(best.m[r].map(function(x){return x?1:0;}));}
    return {matrix:out,version:v,mask:best.mask,size:best.size};
  }
  function autoLevel(url){ // prefer H, drop if too long for v<=10
    var levels=['H','Q','M','L'];for(var i=0;i<levels.length;i++){try{return generate(url,levels[i]);}catch(e){}}throw new Error("URL too long");}
  function toSVG(res,opt){opt=opt||{};var fg=opt.fg||'#0C6E5B',bg=opt.bg||'#ffffff',quiet=opt.quiet==null?4:opt.quiet,mod=opt.module||10;
    var s=res.size,N=(s+2*quiet)*mod,p=['<svg xmlns="http://www.w3.org/2000/svg" width="'+N+'" height="'+N+'" viewBox="0 0 '+N+' '+N+'" shape-rendering="crispEdges"><rect width="'+N+'" height="'+N+'" fill="'+bg+'"/>'];
    for(var r=0;r<s;r++)for(var c=0;c<s;c++)if(res.matrix[r][c])p.push('<rect x="'+((c+quiet)*mod)+'" y="'+((r+quiet)*mod)+'" width="'+mod+'" height="'+mod+'" fill="'+fg+'"/>');
    p.push('</svg>');return p.join('');}
  function toCanvas(res,canvas,opt){opt=opt||{};var fg=opt.fg||'#0C6E5B',bg=opt.bg||'#ffffff',quiet=opt.quiet==null?4:opt.quiet,scale=opt.scale||12;
    var s=res.size,N=(s+2*quiet)*scale,ctx=canvas.getContext('2d');canvas.width=N;canvas.height=N;ctx.fillStyle=bg;ctx.fillRect(0,0,N,N);ctx.fillStyle=fg;
    for(var r=0;r<s;r++)for(var c=0;c<s;c++)if(res.matrix[r][c])ctx.fillRect((c+quiet)*scale,(r+quiet)*scale,scale,scale);}
  function _pen(url,level){var bytes=Array.from(new TextEncoder().encode(url)),v=chooseVer(bytes.length,level);var seq=structure(bitstream(bytes,v,level),v,level);var out=[];for(var mask=0;mask<8;mask++){var bm=buildMatrix(v,level,seq,mask);placeFormat(bm.m,bm.size,level,mask);placeVersion(bm.m,bm.size,v);out.push(penalty(bm.m,bm.size));}return out;}
  var API={generate:generate,auto:autoLevel,toSVG:toSVG,toCanvas:toCanvas,decode:decodeMatrix,_pen:_pen};
  if(typeof module!=='undefined'&&module.exports)module.exports=API;
  global.SelahQR=API;
})(typeof window!=='undefined'?window:globalThis);
