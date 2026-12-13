'use strict';
// Mermerin Sesi: a midnight nave of marble figures.
// Each frame is a window: its statue is rendered from the visitor's own position (off-axis
// projection), so it keeps depth and parallax; in front of a work the visitor can walk around it.
const T=THREE,$=s=>document.querySelector(s),canvas=$('canvas');
const renderer=new T.WebGLRenderer({canvas,antialias:false,powerPreference:'high-performance'});
renderer.setClearColor(0x000000,1);
const PI=Math.PI,reduced=matchMedia('(prefers-reduced-motion: reduce)');
const clock=new T.Clock(),clamp=T.MathUtils.clamp;
const glf=n=>Number.isInteger(n)?n+'.0':String(n);

/* ------------------------------------------------------------ layout (metres) */
// Human eye height stays fixed as the bays and vault grow.
const HALF=12,BAY=15,FIRST=16,BAYS=6,EYE=1.62;
const OW=9.6,OH=19.2,RAIL=.78,OY=RAIL+OH/2;
const SPRING=40,RISE=HALF*Math.sqrt(3),CROWN=SPRING+RISE;
const Z_REAR=-(FIRST-1.5*BAY),Z_FAR=-(FIRST+(BAYS+.5)*BAY),LEN=Z_REAR-Z_FAR,ZMID=(Z_REAR+Z_FAR)/2;
const DADO=1.2,COURSE=21.3,BAND=25.5;
const WIN_W=6.4,WIN_LO=26.5,WIN_SPRING=48,REVEAL=1.35;
const ROSE_Y=37,ROSE_R=8.2;
const stops=[0,...Array.from({length:BAYS*2-1},(_,i)=>FIRST+i*BAY/2)];

/* ------------------------------------------------------------ textures */
const manager=new T.LoadingManager(),loader=new T.TextureLoader(manager);
const aniso=Math.min(8,renderer.capabilities.getMaxAnisotropy());
function load(src,{srgb=true,wrapS=T.RepeatWrapping,wrapT=wrapS,mips=true}={}){
  const t=loader.load(src);
  t.colorSpace=srgb?T.SRGBColorSpace:T.NoColorSpace;t.wrapS=wrapS;t.wrapT=wrapT;t.anisotropy=aniso;
  if(!mips){t.generateMipmaps=false;t.minFilter=T.LinearFilter}
  return t;
}
const tex={
  floor:load(ART.textures.floor),wall:load(ART.textures.wall),stone:load(ART.textures.stone),
  walnut:load(ART.textures.walnut),tracery:load(ART.textures.tracery),
  lancet:load(ART.textures.lancet,{wrapS:T.ClampToEdgeWrapping,wrapT:T.MirroredRepeatWrapping}),
  rose:load(ART.textures.rose,{wrapS:T.ClampToEdgeWrapping}),
  frame:load(ART.textures.frame,{wrapS:T.ClampToEdgeWrapping,wrapT:T.MirroredRepeatWrapping})
};
// Smooth tileable value noise (R and G are independent), for mist, glass and small variation.
const noiseMap=(()=>{
  const n=256,data=new Uint8Array(n*n*4);
  const hash=(i,j,o)=>{let h=(i*374761393+j*668265263+o*1442695041)|0;h=Math.imul(h^(h>>>13),1274126177);return((h^(h>>>16))>>>0)/4294967295};
  const value=(x,y,o)=>{
    let v=0,a=.5,sum=0;
    for(let k=0;k<5;k++){
      const f=4<<k,fx=x*f,fy=y*f,ix=Math.floor(fx),iy=Math.floor(fy),tx=fx-ix,ty=fy-iy;
      const sx=tx*tx*(3-2*tx),sy=ty*ty*(3-2*ty),g=(i,j)=>hash(((i%f)+f)%f,((j%f)+f)%f,o*7+k);
      const a0=g(ix,iy),a1=g(ix+1,iy),b0=g(ix,iy+1),b1=g(ix+1,iy+1);
      v+=a*((a0+(a1-a0)*sx)*(1-sy)+(b0+(b1-b0)*sx)*sy);sum+=a;a*=.5;
    }
    return v/sum;
  };
  for(let y=0;y<n;y++)for(let x=0;x<n;x++){
    const i=(y*n+x)*4;data[i]=value(x/n,y/n,1)*255;data[i+1]=value(x/n,y/n,2)*255;data[i+2]=value(x/n,y/n,3)*255;data[i+3]=255;
  }
  const t=new T.DataTexture(data,n,n);t.wrapS=t.wrapT=T.RepeatWrapping;
  t.magFilter=T.LinearFilter;t.minFilter=T.LinearMipmapLinearFilter;t.generateMipmaps=true;t.needsUpdate=true;
  return t;
})();

/* ------------------------------------------------------------ geometry helpers */
class Mesher{
  constructor(){this.p=[];this.n=[];this.uv=[];this.m=[];this.i=[]}
  quad(P,N,UV,mat=0){
    const b=this.p.length/3;
    for(let k=0;k<4;k++){
      this.p.push(P[k].x,P[k].y,P[k].z);this.n.push(N[k].x,N[k].y,N[k].z);this.uv.push(UV[k][0],UV[k][1]);this.m.push(mat);
    }
    // wind each quad so that its face agrees with the normals we were given
    const e=new T.Vector3().subVectors(P[2],P[0]).cross(new T.Vector3().subVectors(P[3],P[1]));
    const sum=new T.Vector3().add(N[0]).add(N[1]).add(N[2]).add(N[3]);
    if(e.dot(sum)>0)this.i.push(b,b+1,b+2,b,b+2,b+3);else this.i.push(b,b+2,b+1,b,b+3,b+2);
  }
  geometry(){
    const g=new T.BufferGeometry();
    g.setAttribute('position',new T.Float32BufferAttribute(this.p,3));
    g.setAttribute('normal',new T.Float32BufferAttribute(this.n,3));
    g.setAttribute('uv',new T.Float32BufferAttribute(this.uv,2));
    g.setAttribute('mat',new T.Float32BufferAttribute(this.m,1));
    g.setIndex(this.i);g.computeBoundingSphere();return g;
  }
}
// Left-hand normals of a 2D profile, smoothed across shallow joints. Profiles are traversed
// with the solid on their right, so these normals face the room.
function profileNormals(P){
  const seg=[];
  for(let i=0;i<P.length-1;i++){
    const a=P[i+1][0]-P[i][0],b=P[i+1][1]-P[i][1],l=Math.hypot(a,b)||1;seg.push([-b/l,a/l]);
  }
  const blend=(s,o)=>{
    if(!o||s[0]*o[0]+s[1]*o[1]<Math.cos(.7))return s;
    const x=s[0]+o[0],y=s[1]+o[1],l=Math.hypot(x,y);return[x/l,y/l];
  };
  return seg.map((s,i)=>[blend(s,seg[i-1]),blend(s,seg[i+1])]);
}
const V=(x,y,z)=>new T.Vector3(x,y,z);
// Sweep an [out, y, mat] profile along a wall run. Offsets are trimmed at inside corners so the runs mitre.
function wallSweep(M,P,run){
  const ns=profileNormals(P);let v=0;
  for(let i=0;i<P.length-1;i++){
    const A=P[i],B=P[i+1],seg=Math.hypot(B[0]-A[0],B[1]-A[1]);
    const at=(q,end)=>{
      const t=end?run.len-q[0]*run.trim[1]:q[0]*run.trim[0];
      return run.o.clone().addScaledVector(run.along,t).addScaledVector(run.inward,q[0]).setY(q[1]);
    };
    const nv=n=>run.inward.clone().multiplyScalar(n[0]).add(V(0,n[1],0)).normalize();
    M.quad([at(A,0),at(B,0),at(B,1),at(A,1)],[nv(ns[i][0]),nv(ns[i][1]),nv(ns[i][1]),nv(ns[i][0])],
      [[0,v],[0,v+seg],[run.len,v+seg],[run.len,v]],A[2]||0);
    v+=seg;
  }
}
/* ------------------------------------------------------------ hall shaders */
const P3=n=>Array.from({length:n},()=>new T.Vector3());
const U={
  pC:{value:P3(BAYS*2)},pR:{value:P3(BAYS*2)},pU:{value:P3(BAYS*2)},pL:{value:P3(BAYS*2)},
  aC:{value:P3(4)},aR:{value:P3(4)},aU:{value:P3(4)},aL:{value:P3(4)},
  sP:{value:P3(BAYS*2+2)},sL:{value:P3(BAYS*2+2)},sC:{value:P3(BAYS*2+2)},sN:{value:P3(BAYS*2+2)},sH:{value:P3(BAYS*2+2)},
  skyAmb:{value:new T.Color(.0021,.003,.0045)},groundAmb:{value:new T.Color(.0015,.0015,.0019)},
  fogColor:{value:new T.Color(.0025,.0038,.006)},fogDensity:{value:.007},capL:{value:new T.Color(0,0,0)},
  noiseMap:{value:noiseMap},mirror:{value:null},res:{value:new T.Vector2(1,1)},
  floorMap:{value:tex.floor},wallMap:{value:tex.wall},stoneMap:{value:tex.stone},
  walnutMap:{value:tex.walnut},frameMap:{value:tex.frame},traceryMap:{value:tex.tracery},
  lancetMap:{value:tex.lancet},roseMap:{value:tex.rose},glassGain:{value:1},
  portalGain:{value:1},wallGain:{value:1},frameGain:{value:1},stoneGain:{value:1}
};
const HEAD=`
#define NP ${BAYS*2}
#define NA 4
#define NS ${BAYS*2+2}
#define PI 3.14159265
${Object.entries({HALF,SPRING,RISE,CROWN,BAY,FIRST,OW,OH,OY,RAIL,DADO,COURSE,BAND,WIN_W,WIN_LO,WIN_SPRING,REVEAL,
  ROSE_Y,ROSE_R,Z_FAR,Z_REAR}).map(([k,v])=>`#define ${k} ${glf(+v.toFixed(5))}`).join('\n')}
uniform vec3 pC[NP];uniform vec3 pR[NP];uniform vec3 pU[NP];uniform vec3 pL[NP];
uniform vec3 aC[NA];uniform vec3 aR[NA];uniform vec3 aU[NA];uniform vec3 aL[NA];
uniform vec3 sP[NS];uniform vec3 sL[NS];uniform vec3 sC[NS];uniform vec3 sN[NS];uniform vec3 sH[NS];
uniform vec3 skyAmb;uniform vec3 groundAmb;uniform vec3 fogColor;uniform vec3 capL;uniform float fogDensity;
uniform sampler2D noiseMap,stoneMap;uniform float portalGain,wallGain,frameGain,stoneGain;
varying vec3 vW;varying vec3 vN;varying vec2 vUv;varying float vMat;
float edgeTerm(vec3 a,vec3 b,vec3 n){vec3 x=cross(a,b);float l=length(x);return l<1e-6?0.:acos(clamp(dot(a,b),-1.,1.))*dot(x,n)/l;}
// Irradiance form factor of a one-sided rectangle (centre c, half extents r and u, emitting along r x u).
// Far away (beyond 2.5 half-diagonals) a rectangle is as good as a point, and far cheaper.
float rectFF(vec3 p,vec3 n,vec3 c,vec3 r,vec3 u){
  vec3 o=p-c;float h=dot(o,cross(r,u));
  if(h<=0.)return 0.;
  float d2=dot(o,o);
  if(d2>6.25*(dot(r,r)+dot(u,u)))return 4.*h*max(-dot(n,o),0.)/(PI*d2*d2);
  vec3 a=normalize(c-r-u-p),b=normalize(c+r-u-p),d=normalize(c+r+u-p),e=normalize(c-r+u-p);
  return max(0.,-(edgeTerm(a,b,n)+edgeTerm(b,d,n)+edgeTerm(d,e,n)+edgeTerm(e,a,n)))*.15915494;
}
vec3 areas(vec3 p,vec3 n){
  vec3 s=vec3(0.);
  if(p.y<26.)for(int i=0;i<NP;i++){vec3 o=p-pC[i];if(dot(o,o)<1444.)s+=pL[i]*rectFF(p,n,pC[i],pR[i],pU[i]);}
  for(int i=0;i<NA;i++)s+=aL[i]*rectFF(p,n,aC[i],aR[i],aU[i]);
  return s;
}
// Framing projectors: each lamp's beam is shuttered to a rectangle on its wall (centre sC, facing sN,
// half extents sH.xy, edge softness sH.z), with a faint spill beyond it.
float beam(int i,vec3 p){
  vec3 dp=p-sP[i];float den=dot(dp,sN[i]);
  if(den>-1e-4)return 0.;
  vec3 q=sP[i]+dp*(dot(sC[i]-sP[i],sN[i])/den)-sC[i];
  vec3 t=normalize(cross(vec3(0.,1.,0.),sN[i]));
  vec2 w=abs(vec2(dot(q,t),q.y))-sH[i].xy;
  float e=length(max(w,0.))+min(max(w.x,w.y),0.);
  return mix(.09*(1.-smoothstep(.6,4.,e)),1.,1.-smoothstep(.02,sH[i].z,e));
}
vec3 spots(vec3 p,vec3 n){
  vec3 s=vec3(0.);
  for(int i=0;i<NS;i++){
    vec3 o=p-sC[i];if(dot(o,o)>625.)continue;
    vec3 d=sP[i]-p;float q=dot(d,d);d*=inversesqrt(q);
    s+=sL[i]*beam(i,p)*max(dot(n,d),0.)/q;
  }
  return s;
}
// Uplights hidden on the capitals: a line of light along each side at the springing, thrown upward
// into the vault. An infinite line source gives irradiance ~ cos / r.
vec3 uplight(vec3 p,vec3 n){
  vec3 s=vec3(0.);
  for(int k=0;k<2;k++){
    vec2 d=vec2((float(k)*2.-1.)*(HALF-.4)-p.x,SPRING-.2-p.y);float r2=dot(d,d)+.25;vec2 dn=d*inversesqrt(r2);
    s+=vec3(max(dot(n.xy,dn),0.)*smoothstep(.1,-.45,dn.y)*inversesqrt(r2));
  }
  return capL*s*smoothstep(Z_FAR,Z_FAR+3.,p.z)*smoothstep(Z_REAR,Z_REAR-3.,p.z);
}
float bayCentre(float z);
vec3 light(vec3 p,vec3 n,float ao,float spotShade){
  vec3 toWax=vec3(sign(p.x)*(HALF-2.55)-p.x,.67-p.y,-bayCentre(-p.z+BAY*.5)+BAY*.5-p.z);
  vec3 flame=vec3(.53,.19,.05)*max(0.,dot(normalize(toWax),n))/(.46+dot(toWax,toWax));
  return (flame+areas(p,n)+spots(p,n)*spotShade+uplight(p,n))*mix(1.,ao,.7)+mix(groundAmb,skyAmb,n.y*.5+.5)*ao;
}
// Highlight of a rectangle in a glossy surface: the point of the rectangle nearest the mirror ray.
float rectSpec(vec3 p,vec3 n,vec3 v,vec3 c,vec3 r,vec3 u,float shine){
  vec3 N=cross(r,u);
  if(dot(p-c,N)<=0.)return 0.;
  vec3 R=reflect(-v,n);float dn=dot(R,N);
  if(dn>-1e-4)return 0.;
  vec3 h=p+R*(dot(c-p,N)/dn)-c;
  vec2 q=clamp(vec2(dot(h,r)/dot(r,r),dot(h,u)/dot(u,u)),-1.,1.);
  vec3 L=normalize(c+r*q.x+u*q.y-p);
  return pow(max(dot(L,R),0.),shine)*max(dot(n,L),0.);
}
vec3 fogged(vec3 c,vec3 p){return mix(fogColor,c,exp(-fogDensity*length(p-cameraPosition)));}
float hash(vec2 p){return fract(sin(dot(p,vec2(127.1,311.7)))*43758.5453);}
// Equilateral pointed arch of half width a, sill and springing heights: signed distance, negative inside.
float arch(vec2 q,float a,float sill,float spring){
  if(q.y<spring)return max(abs(q.x)-a,sill-q.y);
  return max(length(q-vec2(a,spring)),length(q+vec2(a,-spring)))-2.*a;
}
// Clerestory lancet: the opening, then its two lights and the oculus over them (negative = glass).
float lancet(vec2 q){return arch(q,WIN_W*.5,WIN_LO,WIN_SPRING);}
#define MULL .19
float lights(vec2 q){
  float b=(WIN_W*.5-MULL)*.5,cx=MULL+b;
  return min(arch(q-vec2(cx,0.),b-.07,WIN_LO+.12,WIN_SPRING),arch(q+vec2(cx,0.),b-.07,WIN_LO+.12,WIN_SPRING));
}
vec2 oculus(){float b=(WIN_W*.5-MULL)*.5;return vec2(WIN_SPRING+b*1.732+1.12,.97);}
// Nearest clerestory bay centre (distance down the hall) for a point at hall depth z = -p.z.
float bayCentre(float z){return FIRST+floor((z-FIRST)/BAY+.5)*BAY;}
// Coursed ashlar: joint mask (1 on the stone, 0 in the joint), w = (along, up) in metres.
float ashlar(vec2 w){
  float row=floor(w.y/.62);vec2 f=fract(vec2(w.x/1.24+row*.5,w.y/.62));
  vec2 d=min(f,1.-f)*vec2(1.24,.62);return smoothstep(.006,.02,min(d.x,d.y));
}
vec3 stoneAlb(vec2 w){return texture2D(stoneMap,w*.23).rgb*vec3(.55,.64,.78)*stoneGain;}
`;
const VS=`attribute float mat;varying vec3 vW;varying vec3 vN;varying vec2 vUv;varying float vMat;
void main(){vec4 w=modelMatrix*vec4(position,1.);vW=w.xyz;vN=normalize(mat3(modelMatrix)*normal);vUv=uv;vMat=mat;
gl_Position=projectionMatrix*viewMatrix*w;}`;
const FS={
floor:`uniform sampler2D mirror,roseMap;uniform vec2 res;
// Plain polished black stone: no inlay, no joints, only a dim and softened reflection.
void main(){
  vec3 p=vW,n=vec3(0.,1.,0.),v=normalize(cameraPosition-p);
  vec2 s=gl_FragCoord.xy/res;s.y=1.-s.y;
  s+=(texture2D(noiseMap,p.xz*.37).rg-.5)*.006;
  vec3 refl=textureLod(mirror,s,1.6).rgb;
  float F=min(.04+.96*pow(1.-max(dot(n,v),0.),5.),.35);
  float ao=mix(.4,1.,smoothstep(0.,.8,HALF-abs(p.x)));
  vec3 c=vec3(.032,.037,.05)*(spots(p,n)+skyAmb)*ao+refl*F*.82*mix(.35,1.,ao);
  vec2 q=vec2(p.x,(p.z-Z_FAR)*.8-ROSE_Y)/ROSE_R;
  vec3 glass=textureLod(roseMap,.5+.5*q,3.2).rgb;
  c+=glass*vec3(.006,.006,.011)*(1.-smoothstep(.88,1.,length(q)));
  gl_FragColor=vec4(fogged(c,p),1.);
}`,
// Side and end walls: damask behind the pictures, a blind arcade, then coursed stone up into the vault,
// pierced by the clerestory lancets (side walls) and the rose (end walls).
wall:`uniform sampler2D wallMap;
void main(){
  vec3 p=vW,n=normalize(vN);
  bool side=abs(n.x)>.5;
  float along=side?p.z*sign(n.x):p.x*-sign(n.z),h=p.y,z=-p.z;
  if(side){if(lancet(vec2(z-bayCentre(z),h))<0.)discard;}
  else if(length(vec2(p.x,h-ROSE_Y))<ROSE_R)discard;
  float ao=1.,shade=1.;vec3 alb;
  if(h<COURSE){
    alb=texture2D(wallMap,vec2(along,h)/.95).rgb*vec3(.6,.53,.62)*wallGain;
    ao=mix(.45,1.,smoothstep(DADO+.05,DADO+1.,h))*mix(.5,1.,smoothstep(COURSE,COURSE-1.4,h));
    if(side){
      float zb=z-FIRST-BAY*clamp(floor((z-FIRST)/BAY+.5),0.,${glf(BAYS-1)});
      vec2 q=abs(vec2(zb,h-OY))-vec2(OW*.5+RAIL,OH*.5+RAIL);
      float df=length(max(q,0.))+min(max(q.x,q.y),0.);
      ao*=mix(.3,1.,smoothstep(0.,.5,df));
      float below=OY-OH*.5-RAIL-h;
      shade=1.-.85*smoothstep(OW*.5+RAIL+.06,OW*.5+RAIL-.12,abs(zb))*smoothstep(-.01,.02,below)*smoothstep(.24,.05,below);
    }else ao*=mix(.45,1.,smoothstep(0.,1.4,HALF-abs(p.x)));
  }else{
    alb=stoneAlb(vec2(along,h));
    if(h<BAND){
      // blind arcade: cusped pointed niches every 1.2 m
      vec2 q=vec2((fract(along/1.2+.5)-.5)*1.2,h);
      float d=arch(q,.42,COURSE+.78,BAND-.95);
      float trefoil=length(q-vec2(0.,BAND-.62))-.17;
      ao=d<0.?.42+.25*smoothstep(-.02,-.25,-trefoil):1.;
      vec3 t=side?vec3(0.,0.,1.):vec3(1.,0.,0.);
      float edge=1.-smoothstep(0.,.05,abs(d));
      n=normalize(n+edge*.9*(sign(-d)*.5)*normalize(t*q.x+vec3(0.,max(q.y-BAND+.95,0.),0.)+vec3(0.,.001,0.)));
      alb*=mix(1.,.8,step(d,0.));
    }else{
      alb*=mix(.55,1.,ashlar(vec2(along,h)));
      ao=mix(.6,1.,smoothstep(BAND,BAND+1.,h));
    }
  }
  vec3 c=alb*light(p,n,ao,shade);
  gl_FragColor=vec4(fogged(c,p),1.);
}`,
stone:`
void main(){
  vec3 p=vW,n=normalize(vN);
  vec3 w=pow(abs(n),vec3(4.));w/=w.x+w.y+w.z;
  vec3 alb=(texture2D(stoneMap,p.zy*.4).rgb*w.x+texture2D(stoneMap,p.xz*.4).rgb*w.y+texture2D(stoneMap,p.xy*.4).rgb*w.z)*vec3(.55,.64,.78)*stoneGain;
  float ao=mix(1.,.55,vMat);
  vec3 c=alb*light(p,n,ao,1.);
  vec3 moon=normalize(vec3(-sign(p.x),.48,.64));
  c+=alb*vec3(.022,.032,.052)*pow(max(0.,dot(moon,n)),3.)*mix(.34,1.,smoothstep(0.,24.,p.y));
  gl_FragColor=vec4(fogged(c,p),1.);
}`,
dado:`uniform sampler2D floorMap;
void main(){
  vec3 p=vW,n=normalize(vN),v=normalize(cameraPosition-p);
  vec2 w=abs(n.x)>.5?vec2(p.z,p.y):vec2(p.x,p.y);
  vec3 alb=texture2D(floorMap,w*.34).rgb*1.2;
  float ao=mix(.55,1.,smoothstep(0.,.5,p.y));
  vec3 c=alb*mix(groundAmb,skyAmb,n.y*.5+.5)*ao;
  for(int i=0;i<NP;i++){vec3 o=p-pC[i];if(dot(o,o)<1444.)c+=pL[i]*rectSpec(p,n,v,pC[i],pR[i],pU[i],60.)*.06;}
  gl_FragColor=vec4(fogged(c,p),1.);
}`,
// The vault webs carry painted tracery, as Milan's do; mat is the distance to the nearest rib.
vault:`uniform sampler2D traceryMap;
void main(){
  vec3 p=vW,n=normalize(vN);
  vec3 alb=texture2D(traceryMap,vUv).rgb*vec3(.38,.43,.54)*stoneGain;
  float ao=mix(.55,1.,smoothstep(0.,1.1,vMat));
  vec3 c=alb*light(p,n,ao,1.);
  gl_FragColor=vec4(fogged(c,p),1.);
}`,
frame:`uniform sampler2D frameMap,walnutMap;
void main(){
  vec3 p=vW,n=normalize(vN),v=normalize(cameraPosition-p);
  vec3 alb=vMat<.5?texture2D(frameMap,vUv).rgb:texture2D(walnutMap,vUv*vec2(.6,1.)).rgb*.5;
  float u=vUv.x;
  float bead=pow(.5+.5*cos(vUv.y*${glf(2*PI*16)}),3.);
  float ridge=abs(u-.5);
  float gold=vMat>.5?0.:max(smoothstep(.24,.33,ridge),smoothstep(.024,.16,alb.r-alb.b));
  float carving=.58+.42*bead+.26*cos(110.*u);
  alb=mix(alb*frameGain,vec3(.88,.54,.19)*carving*(.48+alb.r),gold);
  vec3 c=alb*light(p,n,1.,1.)*(1.-.45*gold);
  vec3 sp=vec3(0.);
  for(int i=0;i<NP;i++){vec3 o=p-pC[i];if(dot(o,o)<144.)sp+=pL[i]*rectSpec(p,n,v,pC[i],pR[i],pU[i],mix(14.,90.,gold));}
  for(int i=0;i<NS;i++){
    vec3 o=p-sC[i];if(dot(o,o)>196.)continue;
    vec3 d=sP[i]-p;float q=dot(d,d);d*=inversesqrt(q);
    sp+=sL[i]*beam(i,p)/q*pow(max(dot(n,normalize(d+v)),0.),mix(16.,80.,gold))*max(dot(n,d),0.)*mix(.4,4.,gold);
  }
  c+=sp*mix(vec3(.03),alb*1.8,gold);
  gl_FragColor=vec4(fogged(c,p),1.);
}`,
portal:`uniform sampler2D view;uniform float brightness,focus;
void main(){
  vec3 marble=texture2D(view,vUv,-.55).rgb;
  vec3 soft=texture2D(view,vUv,1.55).rgb;
  vec3 c=marble+clamp((marble-soft)*.45,-marble*.2,marble*.14);
  c*=portalGain*brightness;
  vec2 e=min(vUv,1.-vUv)*vec2(OW,OH);
  c*=mix(.35,1.,smoothstep(0.,.34,min(e.x,e.y)));
  gl_FragColor=vec4(mix(fogged(c,vW),c,focus),1.);
}`,
// Clerestory glass, set back in the wall: two lights under an oculus, carved stone between them.
glass:`uniform sampler2D lancetMap,roseMap;uniform float glassGain;
void main(){
  vec3 p=vW,n=normalize(vN);
  float z=-p.z,zc=bayCentre(z);vec2 q=vec2((z-zc)*-sign(p.x),p.y);
  float b=(WIN_W*.5-MULL)*.5,cx=MULL+b;vec2 oc=oculus();
  float lt=lights(q),ring=length(q-vec2(0.,oc.x));
  vec3 c;
  if(lt<0.||ring<oc.y-.08){
    vec3 g;
    if(lt<0.){
      float lx=q.x-sign(q.x)*cx;
      g=texture2D(lancetMap,vec2(lx/(2.*b)+.5,(q.y-WIN_LO)/(6.*b))).rgb;
      float bar=fract((q.y-WIN_LO)/.62);g*=mix(.12,1.,smoothstep(.0,.02,min(bar,1.-bar)));
    }else g=texture2D(roseMap,(q-vec2(0.,oc.x))/(2.*oc.y-.16)+.5).rgb;
    c=g*g*glassGain;                                    // backlit glass, a deep night glow
  }else{
    float d=min(lt,ring-oc.y);
    vec3 alb=stoneAlb(q)*mix(.6,1.,smoothstep(0.,.05,abs(d)));
    c=alb*light(p,n,.75,1.);
  }
  gl_FragColor=vec4(fogged(c,p),1.);
}`,
// The rose: the GPT glass and its carved tracery, told apart by colour (pale grey = stone).
rose:`uniform sampler2D roseMap;uniform float glassGain;
void main(){
  vec3 p=vW,n=normalize(vN);
  vec2 q=vec2(p.x*sign(n.z),p.y-ROSE_Y);
  vec3 t=texture2D(roseMap,q/(2.*ROSE_R)+.5).rgb;
  float sat=max(t.r,max(t.g,t.b))-min(t.r,min(t.g,t.b)),l=dot(t,vec3(.3,.59,.11));
  float stone=smoothstep(.2,.1,sat)*smoothstep(.18,.4,l)+step(ROSE_R-.03,length(q));
  vec3 c=mix(t*t*glassGain*1.7,stoneAlb(q)*(.4+.6*l)*light(p,n,.8,1.),clamp(stone,0.,1.));
  gl_FragColor=vec4(fogged(c,p),1.);
}`
};
function hallMaterial(kind,extra={},defines={}){
  return new T.ShaderMaterial({uniforms:{...U,...extra},defines,vertexShader:VS,fragmentShader:HEAD+FS[kind]});
}
const M={
  floor:hallMaterial('floor'),wall:hallMaterial('wall'),stone:hallMaterial('stone'),dado:hallMaterial('dado'),
  vault:hallMaterial('vault'),frame:hallMaterial('frame'),glass:hallMaterial('glass'),rose:hallMaterial('rose')
};

/* ------------------------------------------------------------ the hall */
const scene=new T.Scene(),camera=new T.PerspectiveCamera(64,1,.08,300);
function add(geo,mat,x=0,y=0,z=0,ry=0,parent=scene){
  const m=new T.Mesh(geo,mat);m.position.set(x,y,z);m.rotation.y=ry;parent.add(m);return m;
}
const floor=add(new T.PlaneGeometry(2*HALF,LEN),M.floor,0,0,ZMID);floor.rotation.x=-PI/2;
for(const s of [-1,1])add(new T.PlaneGeometry(LEN,CROWN+.5),M.wall,s*HALF,(CROWN+.5)/2,ZMID,-s*PI/2);
for(const [z,ry] of [[Z_FAR,0],[Z_REAR,PI]])add(new T.PlaneGeometry(2*HALF,CROWN+.5),M.wall,0,(CROWN+.5)/2,z,ry);
{ // mouldings that run around the room, mitred at the corners: dado, the string course under the
  // arcade (it hides the picture lights and the uplight coves) and the one over it
  const runs=[
    {o:V(-HALF,0,Z_REAR),along:V(0,0,-1),inward:V(1,0,0),len:LEN,trim:[1,1]},
    {o:V(HALF,0,Z_FAR),along:V(0,0,1),inward:V(-1,0,0),len:LEN,trim:[1,1]},
    {o:V(HALF,0,Z_REAR),along:V(-1,0,0),inward:V(0,0,-1),len:2*HALF,trim:[1,1]},
    {o:V(-HALF,0,Z_FAR),along:V(1,0,0),inward:V(0,0,1),len:2*HALF,trim:[1,1]}
  ];
  const c=COURSE,course=[[0,c+.62],[.3,c+.62],[.3,c+.74],[.36,c+.74],[.42,c+.62],[.44,c+.46],[.38,c+.4],[.38,c+.3],
    [.32,c+.24],[.22,c+.14],[.14,c+.05],[.12,c],[0,c]];
  const b=BAND,band=[[0,b+.3],[.2,b+.26],[.24,b+.2],[.24,b+.12],[.18,b+.08],[.12,b],[0,b-.04]];
  const cap=[[0,DADO+.07],[.1,DADO+.07],[.125,DADO+.05],[.125,DADO+.02],[.095,DADO],[.08,DADO]];
  const body=[[.08,DADO],[.08,.2]],base=[[.08,.2],[.11,.18],[.11,0]];
  const MS=new Mesher(),MD=new Mesher();
  // The frames stand on the floor, so the side walls carry no skirting or wainscot to run into them;
  // only the end walls keep theirs, cut square into the corners.
  for(const r of runs){
    wallSweep(MS,course,r);wallSweep(MS,band,r);
    if(r.along.z)continue;
    const e={...r,trim:[0,0]};
    wallSweep(MS,cap,e);wallSweep(MS,base,e);wallSweep(MD,body,e);
  }
  add(MS.geometry(),M.stone);add(MD.geometry(),M.dado);
}
// Integrate the rose window's light along the visible part of each ray.
const shaft=add(new T.BoxGeometry(2*ROSE_R,ROSE_Y+ROSE_R,60),new T.ShaderMaterial({
  uniforms:U,vertexShader:VS,side:T.BackSide,transparent:true,depthWrite:false,depthTest:false,blending:T.AdditiveBlending,
  fragmentShader:HEAD+`uniform sampler2D roseMap;
  void main(){
    vec3 r=vW-cameraPosition;
    float end=1.;
    if(r.y<0.)end=min(end,-cameraPosition.y/r.y);
    if(r.z<0.)end=min(end,(Z_FAR-cameraPosition.z)/r.z);
    vec3 beam=vec3(0.);
    for(int i=0;i<7;i++){
      vec3 p=cameraPosition+r*end*(float(i)+.5)/7.;
      vec2 q=vec2(p.x,p.y+(p.z-Z_FAR)*.8-ROSE_Y)/ROSE_R;
      vec3 g=textureLod(roseMap,q*.5+.5,5.5).rgb;
      beam+=(g+vec3(.023,.019,.016))*(1.-smoothstep(.6,1.,length(q)))*smoothstep(0.,5.,p.y);
    }
    gl_FragColor=vec4(beam*length(r)*end*.000052,1.);
  }`
}),0,(ROSE_Y+ROSE_R)/2,Z_FAR+30);

const timeUniform={value:0};
// Layer thin shafts from the upper lancets. The falloff and broken bands
// follow the glass, so the shafts stay put as the viewer moves.
const rays=new T.Group();scene.add(rays);
const rayMat=new T.ShaderMaterial({
  transparent:true,depthWrite:false,blending:T.AdditiveBlending,side:T.DoubleSide,
  uniforms:U,vertexShader:VS,fragmentShader:HEAD+`
  void main(){
    float t=vUv.y,u=vUv.x-.5;
    float strip=texture2D(noiseMap,vec2(.93*u,.28)).r;
    float bands=.28+.72*smoothstep(.37,.65,strip);
    float gap=.85+.15*smoothstep(.0,.09,abs(u));
    float edge=1.-smoothstep(.18,.5,abs(u));
    float haze=smoothstep(.02,.53,t)*(1.-smoothstep(.78,1.,t));
    float cut=smoothstep(0.,5.,abs(cameraPosition.z-vW.z));
    gl_FragColor=vec4(vec3(.009,.0078,.0058),edge*bands*gap*haze*cut);
  }`
});
for(const i of [1,4]){
  const g=new T.PlaneGeometry(1,1),p=g.attributes.position;
  for(let j=0;j<p.count;j++){
    const t=p.getY(j)+.5;
    p.setXYZ(j,4-16*t+p.getX(j)*(7-4.8*t),t*36,0);
  }
  add(g,rayMat,0,0,-(FIRST+i*BAY),0,rays);
}

function motes(count,width,height,depth){
  const geo=new T.BufferGeometry(),points=new Float32Array(count*3);
  for(let i=0;i<count;i++){
    points[3*i]=(Math.random()-.5)*width;points[3*i+1]=Math.random()*height;points[3*i+2]=(Math.random()-.5)*depth;
  }
  geo.setAttribute('position',new T.BufferAttribute(points,3));
  const dust=new T.Points(geo,new T.ShaderMaterial({
    uniforms:{time:timeUniform},transparent:true,depthWrite:false,blending:T.AdditiveBlending,
    vertexShader:`uniform float time;varying float a;
    void main(){
      vec3 p=position;
      p.x+=.17*sin(time*.21+p.z);p.y+=.3*sin(time*.34+p.x*5.);
      vec4 v=modelViewMatrix*vec4(p,1.);
      a=smoothstep(.5,2.,-v.z)*(1.-smoothstep(8.,32.,-v.z))*(.6+.4*sin(time*.6+p.y*7.));
      gl_Position=projectionMatrix*v;gl_PointSize=clamp(19./max(-v.z,.1),1.,4.);
    }`,
    fragmentShader:`varying float a;void main(){gl_FragColor=vec4(.13,.098,.06,a*(1.-smoothstep(.0,.5,length(gl_PointCoord-.5))));}`
  }));
  return dust;
}
const dust=motes(5200,22,23,LEN);dust.position.set(0,.25,ZMID);scene.add(dust);

// Vault: equilateral pointed quadripartite bays with level crowns. In each quarter bay, with u the
// distance from the wall (0) to the crown line (1) and v from the transverse rib (0) to mid-bay (1),
// the surface is y = SPRING + RISE*P(max(u,v)): two pointed tunnels meeting along the diagonal groins.
const Pa=d=>Math.sqrt(Math.max(0,4-(2-d)*(2-d)))/Math.sqrt(3);
const dPa=d=>(2-d)/Math.sqrt(Math.max(1e-6,4-(2-d)*(2-d)))/Math.sqrt(3);
const arcTable=(scale)=>{ // arc length along the profile from the springing, for a half span `scale`
  const n=400,t=[0];
  for(let i=1;i<=n;i++){const a=(i-1)/n,b=i/n;t.push(t[i-1]+Math.hypot((b-a)*scale,RISE*(Pa(b)-Pa(a))))}
  return d=>{const f=Math.min(1,Math.max(0,d))*n,i=Math.min(n-1,Math.floor(f));return t[i]+(t[i+1]-t[i])*(f-i)};
};
const arcX=arcTable(HALF),arcZ=arcTable(BAY/2),TILE=3.6;
const bounds=Array.from({length:BAYS+3},(_,k)=>Z_REAR-k*BAY);   // transverse ribs, end walls included
{
  const MV=new Mesher(),NS=22,L=BAY/2;
  for(let k=0;k<bounds.length-1;k++)for(const sx of [-1,1])for(const half of [0,1]){
    const zr=half?bounds[k+1]:bounds[k],dir=half?1:-1;
    const X=u=>sx*HALF*(1-u),Z=v=>zr+dir*v*L,Y=d=>SPRING+RISE*Pa(d);
    for(const web of ['A','B'])for(let i=0;i<NS;i++)for(let j=0;j<NS;j++){
      // primary coordinate eases in near the springing, where the surface is steep
      const pt=(a,b)=>{
        const m=(a/NS)**1.6,s=b/NS,u=web==='A'?m:m*s,v=web==='A'?m*s:m;
        const g=web==='A'?RISE*dPa(Math.max(m,1e-4))/(-sx*HALF):RISE*dPa(Math.max(m,1e-4))/(dir*L);
        const nrm=web==='A'?V(g,-1,0).normalize():V(0,-1,g).normalize();
        const dist=web==='A'?Math.min((u-v)*Math.min(HALF,L),v*L):Math.min((v-u)*Math.min(HALF,L),u*HALF);
        const uv=web==='A'?[Z(v)/TILE,arcX(m)/TILE]:[X(u)/TILE,arcZ(m)/TILE];
        return {p:V(X(u),Y(m),Z(v)),n:nrm,uv,d:dist};
      };
      const q=[pt(i,j),pt(i+1,j),pt(i+1,j+1),pt(i,j+1)];
      MV.quad(q.map(o=>o.p),q.map(o=>o.n),q.map(o=>o.uv),0);
      MV.m.splice(-4,4,...q.map(o=>o.d));
    }
  }
  add(MV.geometry(),M.vault);
}
// Ribs: a pear-shaped profile [across, down from the vault] swept along each rib's curve.
const RIB=[[-.17,-.04],[-.17,.1],[-.13,.2],[-.06,.27],[0,.31],[.06,.27],[.13,.2],[.17,.1],[.17,-.04]].map(([a,b])=>[a*2.3,b*2.5]);
function sweep(Mm,prof,path,ao=0){ // path: [{p,b,o}] position, across axis, down axis (into the room)
  const ns=profileNormals(prof);let len=0;
  for(let k=0;k<path.length-1;k++){
    const A=path[k],B=path[k+1],seg=A.p.distanceTo(B.p);
    for(let i=0;i<prof.length-1;i++){
      const pa=prof[i],pb=prof[i+1],[na,nb]=ns[i];
      const at=(f,q)=>f.p.clone().addScaledVector(f.b,q[0]).addScaledVector(f.o,q[1]);
      const nv=(f,n)=>f.b.clone().multiplyScalar(n[0]).addScaledVector(f.o,n[1]).normalize();
      Mm.quad([at(A,pa),at(A,pb),at(B,pb),at(B,pa)],[nv(A,na),nv(A,nb),nv(B,nb),nv(B,na)],
        [[len,i/prof.length],[len,(i+1)/prof.length],[len+seg,(i+1)/prof.length],[len+seg,i/prof.length]]);
      Mm.m.splice(-4,4,ao,ao,ao,ao);
    }
    len+=seg;
  }
}
function frames(points,side){ // build {p,b,o} along a polyline; o is the down/inward axis, b = t x o
  return points.map((p,i)=>{
    const t=points[Math.min(i+1,points.length-1)].clone().sub(points[Math.max(i-1,0)]).normalize();
    const b=side.clone().sub(t.clone().multiplyScalar(side.dot(t))).normalize();
    const o=new T.Vector3().crossVectors(t,b).normalize();
    if(o.y>0||(Math.abs(o.y)<.1&&o.dot(V(-Math.sign(p.x)||1,0,0))<0))o.negate();
    return {p,b,o};
  });
}
{
  const MR=new Mesher(),n=40,L=BAY/2;
  for(let k=0;k<bounds.length;k++){
    const zb=bounds[k],end=k===0||k===bounds.length-1;
    const zr=end?zb+(k===0?-.17:.17):zb;
    // transverse rib: two arcs meeting at the crown
    for(const sx of [-1,1]){
      const pts=[];for(let i=0;i<=n;i++){const d=(i/n)**1.3;pts.push(V(sx*HALF*(1-d),SPRING+RISE*Pa(d),zr))}
      const C=V(-sx*HALF,SPRING,zr);   // each arc is centred on the opposite springing
      sweep(MR,RIB,pts.map(p=>({p,b:V(0,0,1),o:C.clone().sub(p).normalize()})));
    }
    if(k===bounds.length-1)break;
    // diagonal ribs over the groins, from each corner to the bay's centre
    for(const sx of [-1,1])for(const half of [0,1]){
      const z0=half?bounds[k+1]:bounds[k],dir=half?1:-1,pts=[];
      for(let i=0;i<=n;i++){const d=(i/n)**1.3;pts.push(V(sx*HALF*(1-d),SPRING+RISE*Pa(d),z0+dir*d*L))}
      sweep(MR,RIB,frames(pts,V(-sx*HALF,0,dir*L).normalize().cross(V(0,1,0)).normalize()));
    }
    // wall ribs along the lunettes
    for(const sx of [-1,1])for(const half of [0,1]){
      const z0=half?bounds[k+1]:bounds[k],dir=half?1:-1,mid=bounds[k]-L,pts=[];
      for(let i=0;i<=n;i++){const d=(i/n)**1.3;pts.push(V(sx*(HALF-.12),SPRING+RISE*Pa(d),z0+dir*d*L))}
      sweep(MR,RIB.map(([a,b])=>[a*.7,b*.8]),pts.map((p,i)=>{
        const t=pts[Math.min(i+1,n)].clone().sub(pts[Math.max(i-1,0)]).normalize(),o=V(0,-t.z,t.y);
        if(o.dot(V(0,SPRING-p.y,mid-p.z))<0)o.negate();
        return {p,b:V(1,0,0),o};
      }));
    }
    // boss where the diagonals cross
    const boss=new T.Mesh(new T.CylinderGeometry(.42,.3,.34,16),M.stone);boss.position.set(0,CROWN-.2,bounds[k]-L);scene.add(boss);
  }
  // ridge rib along the crown
  sweep(MR,RIB.map(([a,b])=>[a*.8,b*.7]),[{p:V(0,CROWN,Z_REAR),b:V(1,0,0),o:V(0,-1,0)},{p:V(0,CROWN,Z_FAR),b:V(1,0,0),o:V(0,-1,0)}]);
  add(MR.geometry(),M.stone);
}
// Bundled stone piers flank every retable. Sweep the mouldings into pointed arches.
{
  const piers=new Mesher(),arch=new Mesher();
  const ring=(x,z,r,profile,steps=16)=>{
    const path=Array.from({length:steps+1},(_,i)=>{
      const a=i*2*PI/steps,d=V(Math.sin(a),0,Math.cos(a));
      return {p:V(x,0,z).addScaledVector(d,r),b:V(0,1,0),o:d};
    });
    sweep(piers,profile,path);
  };
  const mould=[[0,.53],[.32,.53],[.42,.4],[.5,.4],[.68,.26],[.75,.35],[.86,.35],[1,.18],[1.18,.1],[1.26,.14],[1.36,0]];
  const rim=[[-.72,-.12],[-.72,.2],[-.64,.34],[-.53,.35],[-.49,.23],[-.42,.3],[-.34,.5],[-.14,.56],[0,.65],[.14,.56],[.34,.5],[.42,.3],[.49,.23],[.53,.35],[.64,.34],[.72,.2],[.72,-.12]];
  for(const z of bounds)for(const s of [-1,1]){
    const x=s*(HALF-.84);
    ring(x,z,1,[[0,0],[SPRING,0]]);
    for(let i=0;i<10;i++){
      const a=i*PI/5,r=i%2?.19:.32;
      ring(x+.98*Math.cos(a),z+.98*Math.sin(a),r,[[0,0],[SPRING,0]],10);
    }
    ring(x,z,1.18,mould);
    for(const h of [COURSE-.35,SPRING])ring(x,z,1.18,mould.map(([y,r])=>[h-y,r]).reverse());
    const arc=(span,h,rise,side,along)=>{
      const pts=Array.from({length:33},(_,i)=>{
        const a=PI*i/96;
        return V(x,h,z).addScaledVector(along,2*span*(1-Math.cos(a))).setY(h+rise*Math.sin(a)/Math.sin(PI/3));
      });
      sweep(arch,rim,frames(pts,side));
    };
    arc(Math.abs(x),SPRING,RISE,V(0,0,1),V(-s,0,0));
    for(const d of [-1,1])arc(BAY/2,COURSE-.35,10.8,V(1,0,0),V(0,0,d));
  }
  add(piers.geometry(),M.stone);add(arch.geometry(),M.stone);
}
// Small groups of votives at the feet of the piers.
{
  const wax=new Mesher(),lights=[];
  for(const z of bounds.slice(1,-1))for(const s of [-1,1])for(let i=0;i<7;i++){
    const x=s*(HALF-2.44-.22*Math.cos(3*i)),y=.32+.42*Math.sin(i*7+z)**2,d=z+(i-3)*.24;
    const path=Array.from({length:9},(_,j)=>{
      const n=V(Math.cos(j*PI/4),0,Math.sin(j*PI/4));
      return {p:V(x,0,d).addScaledVector(n,.064),b:V(0,1,0),o:n};
    });
    sweep(wax,[[.32,0],[y,0],[y,-.064]],path);
    lights.push(x,y+.065,d);
  }
  add(wax.geometry(),new T.ShaderMaterial({vertexShader:VS,fragmentShader:`
    varying vec2 vUv;
    void main(){gl_FragColor=vec4(vec3(.075,.037,.012)*(.24+vUv.y),1.);}`}));
  const flames=new T.BufferGeometry();
  flames.setAttribute('position',new T.Float32BufferAttribute(lights,3));
  scene.add(new T.Points(flames,new T.ShaderMaterial({
    transparent:true,depthWrite:false,blending:T.AdditiveBlending,uniforms:{time:timeUniform,res:U.res},
    vertexShader:`uniform float time;uniform vec2 res;varying float gain;
    void main(){
      gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);
      float flicker=.91+.09*sin(position.z*24.+time*4.);
      float span=res.y*projectionMatrix[1][1]/gl_Position.w;
      gl_PointSize=clamp(span,10.,190.);
      gain=flicker*min(1.,span*.08);
    }`,
    fragmentShader:`varying float gain;
    void main(){
      vec2 q=gl_PointCoord-.5;
      float halo=pow(1.-smoothstep(.0,.5,length(q)),4.);
      float wick=1.-smoothstep(.012,.045,length(q*vec2(2.3,1.)));
      gl_FragColor=vec4(vec3(1.,.42,.105)*(.036*halo+1.45*wick),gain);
    }`
  })));
}
// Clerestory: in every bay and on both sides, a lancet set back in the wall, with splayed reveals.
{
  const MJ=new Mesher(),outline=[],n=26,a=WIN_W/2,top=WIN_SPRING+a*Math.sqrt(3);
  outline.push([-a,WIN_LO]);
  for(let i=0;i<=n;i++){const t=PI-PI/3*i/n;outline.push([a+2*a*Math.cos(t),WIN_SPRING+2*a*Math.sin(t)])}
  for(let i=1;i<=n;i++){const t=PI/3-PI/3*i/n;outline.push([-a+2*a*Math.cos(t),WIN_SPRING+2*a*Math.sin(t)])}
  outline.push([a,WIN_LO]);outline.push([-a,WIN_LO]);
  const glassGeo=new T.PlaneGeometry(WIN_W+.4,top-WIN_LO+.4);
  for(let j=-1;j<=BAYS+1;j++)for(const s of [-1,1]){
    // window coordinates (across, up) -> world; across runs to the viewer's right, as in the glass shader
    const zc=-(FIRST+j*BAY),P=(q,d)=>V(s*(HALF+d),q[1],zc+q[0]*s);
    for(let i=0;i<outline.length-1;i++){
      const A=outline[i],B=outline[i+1];
      const t=[B[0]-A[0],B[1]-A[1]],l=Math.hypot(...t),N=V(0,-t[0]/l,t[1]/l*s);   // toward the opening's centre
      MJ.quad([P(A,0),P(B,0),P(B,REVEAL),P(A,REVEAL)],[N,N,N,N],[[0,0],[l,0],[l,REVEAL],[0,REVEAL]]);
      MJ.m.splice(-4,4,0,0,.8,.8);
    }
    add(glassGeo,M.glass,s*(HALF+REVEAL),(top+WIN_LO)/2,zc,-s*PI/2);
  }
  add(MJ.geometry(),M.stone);
}
// The rose windows in both end walls, set back in a deep round reveal.
{
  const MJ=new Mesher(),n=72;
  for(const [z,dir] of [[Z_FAR,1],[Z_REAR,-1]]){
    for(let i=0;i<n;i++){
      const a0=2*PI*i/n,a1=2*PI*(i+1)/n,P=(a,d)=>V(ROSE_R*Math.cos(a),ROSE_Y+ROSE_R*Math.sin(a),z-dir*d);
      const N=a=>V(-Math.cos(a),-Math.sin(a),0);
      MJ.quad([P(a0,0),P(a1,0),P(a1,REVEAL),P(a0,REVEAL)],[N(a0),N(a1),N(a1),N(a0)],[[a0*ROSE_R,0],[a1*ROSE_R,0],[a1*ROSE_R,1],[a0*ROSE_R,1]]);
      MJ.m.splice(-4,4,0,0,.8,.8);
    }
    add(new T.PlaneGeometry(2*ROSE_R+.2,2*ROSE_R+.2),M.rose,0,ROSE_Y,z-dir*REVEAL,dir>0?0:PI);
  }
  add(MJ.geometry(),M.stone);
}

/* ------------------------------------------------------------ frames */
// Florentine cassetta: walnut frieze between a stepped outer moulding and a gilt sight bead.
// Points are [out from the sight edge, depth from the wall, material].
const PROFILE=[[-.012,.05],[-.012,.092],[-.006,.108],[.006,.117],[.02,.12],[.032,.116],[.041,.106],[.046,.096],
  [.052,.092],[.06,.087],[.07,.093],[.09,.098],[.395,.104],[.405,.11],[.414,.122],[.424,.127],[.434,.124],
  [.442,.128],[.452,.14],[.466,.148],[.482,.149],[.494,.142],[.5,.13,1],[.5,0]];
// Where each part of the profile sits across the GPT frame strip (outer edge 0, sight edge 1).
const STRIP=[[.5,0],[.41,.191],[.07,.809],[.045,.872],[-.012,1]];
const stripU=s=>{for(let i=0;i<STRIP.length-1;i++){const [a,u]=STRIP[i],[b,w]=STRIP[i+1];if(s>=b)return u+(w-u)*(a-s)/(a-b)}return 1};
const frameGeometry=(()=>{
  const Mf=new Mesher(),ns=profileNormals(PROFILE),C=[[-1,-1],[1,-1],[1,1],[-1,1]],O=[[0,-1],[1,0],[0,1],[-1,0]];
  const stripLen=RAIL*ART.frameStrip; // metres of rail the strip covers when its width spans the rail
  for(let k=0;k<4;k++){
    const c0=C[k],c1=C[(k+1)%4],o=O[k];
    for(let i=0;i<PROFILE.length-1;i++){
      const A=PROFILE[i],B=PROFILE[i+1],mat=A[2]||0,[na,nb]=ns[i];
      const pt=(q,c)=>V(c[0]*(OW/2+q[0]*2*RAIL),c[1]*(OH/2+q[0]*2*RAIL),q[1]*2*RAIL);
      const nv=n=>V(o[0]*n[0],o[1]*n[0],n[1]).normalize();
      const along=(q,c)=>{const p=pt(q,c);return(k%2?p.y:p.x)*(k===1||k===2?1:-1)};
      const uv=(q,c)=>mat?[along(q,c),q[1]*4]:[stripU(q[0]),along(q,c)/stripLen+.5];
      Mf.quad([pt(A,c0),pt(B,c0),pt(B,c1),pt(A,c1)],[nv(na),nv(nb),nv(nb),nv(na)],[uv(A,c0),uv(B,c0),uv(B,c1),uv(A,c1)],mat);
    }
  }
  return Mf.geometry();
})();

/* ------------------------------------------------------------ realms: real statues in a black void */
// Every frame opens onto darkness with one statue in it: a 3D scan, lit by a single hard key from
// high on one side, a cool rim from behind and almost nothing else. The key and rim shadows are baked
// per vertex (build_statues.py), so they cost nothing to draw and never shimmer. The lights live in
// the statue's own space: orbiting the camera walks around a statue whose light stays where it is.
const studioCamera=()=>{const c=new T.PerspectiveCamera();c.matrixAutoUpdate=true;return c};
const STATUE_Z=4.8,BASE_Y=-OH/2+1.19,FIG_H=18.6,FIG_W=11.1;
// Decode a packed statue: delta-coded uint16 positions, back-referenced uint16 indices,
// then the baked terms (occlusion, key, rim) and the key's shadow on the plinth top.
async function unpackStatue(s){
  const bytes=Uint8Array.from(atob(s.mesh),c=>c.charCodeAt(0));
  const buf=await new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer();
  const N=s.verts,M=s.tris,R=s.plinth[0],o=N*6+M*6;
  const dq=new Uint16Array(buf,0,N*3),code=new Uint16Array(buf,N*6,M*3),baked=new Uint8Array(buf,o,N*3);
  const pos=new Float32Array(N*3),bake=new Uint8Array(N*3),q=[0,0,0];
  const k=[0,1,2].map(j=>(s.max[j]-s.min[j])/65535);
  const foot=[Infinity,-Infinity,Infinity,-Infinity];
  for(let i=0;i<N;i++){
    for(let j=0;j<3;j++){q[j]=(q[j]+dq[i*3+j])&65535;pos[i*3+j]=s.min[j]+q[j]*k[j];bake[i*3+j]=baked[j*N+i]}
    if(pos[i*3+1]<.02){
      foot[0]=Math.min(foot[0],pos[i*3]);foot[1]=Math.max(foot[1],pos[i*3]);
      foot[2]=Math.min(foot[2],pos[i*3+2]);foot[3]=Math.max(foot[3],pos[i*3+2]);
    }
  }
  const idx=new Uint16Array(M*3);let hw=0;
  for(let i=0;i<M*3;i++){const c=code[i];idx[i]=c?hw-c:hw++}
  const g=new T.BufferGeometry();
  g.setAttribute('position',new T.BufferAttribute(pos,3));
  g.setAttribute('bake',new T.BufferAttribute(bake,3,true));
  g.setIndex(new T.BufferAttribute(idx,1));g.computeVertexNormals();g.computeBoundingSphere();
  const shadow=new T.DataTexture(new Uint8Array(buf,o+N*3,R*R).slice(),R,R,T.RedFormat,T.UnsignedByteType);
  shadow.magFilter=shadow.minFilter=T.LinearFilter;shadow.needsUpdate=true;
  return {geometry:g,shadow,foot};
}
const RS={ // shared realm shader parts; everything is in the statue's own space (figure height 1)
light:`uniform vec3 keyDir,rimDir,fillDir,keyC,rimC,fillC,ambC,eye;uniform float gain;
// The key is a spot aimed at the figure: it fades off the plinth and leaves the void black.
float pool(vec3 p){vec3 o=p-vec3(0.,.48,0.);return smoothstep(.98,.4,length(o-keyDir*dot(o,keyDir)));}
vec3 lit(vec3 p,vec3 n,vec3 v,vec3 alb,float ao,float ks,float rs,float gloss){
  float nk=dot(n,keyDir),b=pool(p);
  // light that crosses the terminator inside the stone, warm and soft
  vec3 key=keyC*b*(max(nk,0.)*ks+.06*smoothstep(-.45,.3,nk)*(.3+.7*ks)*vec3(1.,.82,.66));
  float fv=1.-max(dot(n,v),0.);fv*=fv;   // the rim grazes: it lights edges turned away from the eye, not faces
  vec3 rim=rimC*max(dot(n,rimDir),0.)*rs*(.2+1.6*fv);
  vec3 c=alb*(key+rim+fillC*(dot(n,fillDir)*.5+.5)*ao+ambC*ao*(.55+.45*n.y));
  vec3 h=normalize(keyDir+v);
  c+=keyC*b*ks*max(nk,0.)*pow(max(dot(n,h),0.),gloss)*(gloss+8.)*.0035;
  c+=rimC*rs*pow(1.-max(dot(n,v),0.),4.)*smoothstep(-.2,.6,dot(n,rimDir))*.12;
  return c;
}`,
statueVS:`attribute vec3 bake;varying vec3 vP;varying vec3 vN;varying vec3 vB;
void main(){vP=position;vN=normal;vB=bake;gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);}`,
statueFS:`uniform sampler2D noise;varying vec3 vP;varying vec3 vN;varying vec3 vB;
void main(){
  vec3 n=normalize(vN);if(!gl_FrontFacing)n=-n;
  // warm white marble with faint grey veining
  float vein=texture2D(noise,vP.xy*1.3+vP.z*.7).r*.65+texture2D(noise,vP.zy*2.9+.3).g*.35;
  float grain=texture2D(noise,vP.xy*14.+vP.z*6.).b;
  vec3 alb=vec3(.86,.83,.78)*(1.-.18*smoothstep(.018,0.,abs(vein-.53))+.065*(grain-.5));
  #ifdef CAST
    alb*=mix(.46,1.,smoothstep(.07,.115,vP.y));
  #endif
  gl_FragColor=vec4(lit(vP,n,normalize(eye-vP),alb,vB.x,vB.y,vB.z,26.)*gain,1.);
}`,
plinthVS:`varying vec3 vP;varying vec3 vN;void main(){vP=position;vN=normal;gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);}`,
plinthFS:`uniform sampler2D map,shade;uniform vec4 foot;uniform float span,depth;varying vec3 vP;varying vec3 vN;
void main(){
  vec3 n=normalize(vN),w=pow(abs(n),vec3(4.));w/=w.x+w.y+w.z;
  vec3 t=texture2D(map,vP.zy*1.6+.1).rgb*w.x+texture2D(map,vP.xz*1.6+.4).rgb*w.y+texture2D(map,vP.xy*1.6+.7).rgb*w.z;
  vec3 alb=vec3(.035,.035,.04)+t*.42;                 // dark bardiglio
  float ks=1.,ao=1.;
  if(n.y>.5&&vP.y>-.002){
    ks=texture2D(shade,vP.xz/(2.*span)+.5).r;
    ao=mix(.35,1.,smoothstep(0.,.05,max(max(foot.x-vP.x,vP.x-foot.y),max(foot.z-vP.z,vP.z-foot.w))));
  }
  vec3 c=lit(vP,n,normalize(eye-vP),alb,ao,ks,1.,90.)*exp(min(vP.y,0.)*depth);
  c=c*.13+vec3(.018,.02,.028)*(.32+.68*max(0.,n.y))*exp(min(vP.y,0.)*depth);
  gl_FragColor=vec4(c*gain,1.);
}`
};
const lightDir=(x,y,z)=>V(x,y,z).normalize();
function buildRealm(id){
  const st=ART.statues[id],realm=new T.Scene();
  const H=1.32*Math.min(FIG_H,FIG_W/(2*Math.max(-st.min[0],st.max[0])));
  // The statue's own space: plinth top at y=0, figure height 1. Lights are fixed in it.
  const model=new T.Group();model.position.set(0,BASE_Y,-STATUE_Z);model.scale.setScalar(H);realm.add(model);
  const lit={keyDir:{value:V(...st.key)},rimDir:{value:V(...st.rim)},fillDir:{value:lightDir(.62,.12,.78)},
    keyC:{value:new T.Color(1,.93,.82)},rimC:{value:new T.Color(.72,.8,1)},fillC:{value:new T.Color(.8,.86,1)},
    ambC:{value:new T.Color(1,1,1)},eye:{value:V(0,0,0)},gain:{value:1}};
  const statueMat=new T.ShaderMaterial({defines:id<2?{CAST:1}:{},uniforms:{...lit,noise:{value:noiseMap}},vertexShader:RS.statueVS,
    fragmentShader:RS.light+RS.statueFS,side:T.DoubleSide});
  const w={realm,model,H,statueMat,lit,pivot:V(0,BASE_Y+H*.5,-STATUE_Z),
    orbit:{...ZERO},aim:{...ZERO}};
  w.ready=unpackStatue(st).then(({geometry,shadow,foot})=>{
    const body=new T.Mesh(geometry,statueMat);body.frustumCulled=false;model.add(body);
    // Plinth: a dark marble pedestal sized to the statue's footprint, sinking into the dark.
    const m=.05,hx=Math.max(.13,Math.max(-foot[0],foot[1])+m),hz=Math.max(.13,Math.max(-foot[2],foot[3])+m),u=1/H;
    const plinthMat=new T.ShaderMaterial({uniforms:{...lit,map:{value:tex.floor},shade:{value:shadow},
      foot:{value:new T.Vector4(...foot)},span:{value:st.plinth[1]},depth:{value:H*.42}},
      vertexShader:RS.plinthVS,fragmentShader:RS.light+RS.plinthFS});
    for(let i=0;i<9;i++){
      const step=i*.43*u;
      const g=new T.BoxGeometry(2*(hx+step),.22*u,2*(hz+step));
      g.translate(0,-(i+.5)*.22*u,0);
      model.add(new T.Mesh(g,plinthMat));
    }
    w.plinthMat=plinthMat;
  });
  return w;
}

/* ------------------------------------------------------------ works: frame + window + realm */
const ZERO={yaw:0,pitch:0,zoom:0,px:0,py:0,shot:0,gaze:0,lift:0};
const works=[],pickable=[];
const portalGeo=new T.PlaneGeometry(OW+.03,OH+.03);
for(let k=0;k<BAYS;k++)for(const s of [-1,1]){
  const id=k*2+(s+1)/2,z=-(FIRST+k*BAY);
  // On the left wall (s=-1) the frame faces +x and its right-hand side points down the hall.
  const N=V(-s,0,0),Y=V(0,1,0),X=new T.Vector3().crossVectors(Y,N),C=V(s*HALF,OY,z);
  const basis=new T.Matrix4().makeBasis(X,Y,N),q=new T.Quaternion().setFromRotationMatrix(basis);
  const holder=new T.Group();holder.position.copy(C);holder.quaternion.copy(q);scene.add(holder);
  const frame=new T.Mesh(frameGeometry,M.frame);holder.add(frame);
  const rt=new T.WebGLRenderTarget(4,7,{type:T.HalfFloatType,generateMipmaps:true,minFilter:T.LinearMipmapLinearFilter,magFilter:T.LinearFilter});
  rt.texture.anisotropy=aniso;
  const portal=new T.Mesh(portalGeo,hallMaterial('portal',{
    view:{value:rt.texture},brightness:{value:1},focus:{value:0}
  }));
  portal.position.z=.05;holder.add(portal);
  // Cover the expensive wall shader with the opaque frames first.
  portal.renderOrder=-2;frame.renderOrder=-1;
  portal.userData.id=frame.userData.id=id;pickable.push(portal,frame);
  const st=ART.statues[id];
  works[id]={id,s,k,z,C,X,Y,N,holder,portal,frame,rt,eye:studioCamera(),title:st.title,credit:st.credit,
    stop:1+k*2,focus:0,last:V(Infinity,0,0),size:0,...buildRealm(id)};
}
const statuesReady=Promise.all(works.map(w=>w.ready));
// Area and spot lights for the hall shaders.
function emitter(i,arr,c,t,n,hl,hw,L){ // rectangle: centre, unit tangent, unit normal, half length, half width
  U[arr+'C'].value[i].copy(c);U[arr+'R'].value[i].copy(t).multiplyScalar(hl);
  U[arr+'U'].value[i].copy(new T.Vector3().crossVectors(n,t)).multiplyScalar(hw);U[arr+'L'].value[i].copy(L);
}
for(const w of works){
  emitter(w.id,'p',w.C.clone().addScaledVector(w.N,.05),w.X,w.N,OW/2,OH/2,V(0,0,0));
  // Each picture light hides in the string course across the hall, shuttered to its frame.
  U.sP.value[w.id].set(-w.s*(HALF-.5),COURSE+.45,w.z);
  U.sC.value[w.id].copy(w.C).setX(w.s*HALF);U.sN.value[w.id].copy(w.N);U.sH.value[w.id].set(OW/2+RAIL+.12,OH/2+RAIL+.12,.75);
}
// A broad, soft wash on the lower end walls from lamps high over the hall.
for(const [i,z,dir] of [[12,Z_FAR,1],[13,Z_REAR,-1]]){
  U.sP.value[i].set(0,COURSE+.45,z+dir*14);U.sC.value[i].set(0,6,z);U.sN.value[i].set(0,0,dir);U.sH.value[i].set(HALF-1.6,4.6,3.2);
}
// Hidden coves on the string course wash the blind arcade and the clerestory; the uplights on the
// capitals (capL) carry the vault.
emitter(0,'a',V(-HALF+.36,COURSE+.66,ZMID),V(0,0,-1),V(.3,1,0).normalize(),LEN/2,.05,V(0,0,0));
emitter(1,'a',V(HALF-.36,COURSE+.66,ZMID),V(0,0,1),V(-.3,1,0).normalize(),LEN/2,.05,V(0,0,0));
emitter(2,'a',V(0,COURSE+.66,Z_FAR+.36),V(-1,0,0),V(0,1,-.3).normalize(),HALF-.36,.05,V(0,0,0));
emitter(3,'a',V(0,COURSE+.66,Z_REAR-.36),V(1,0,0),V(0,1,.3).normalize(),HALF-.36,.05,V(0,0,0));

/* ------------------------------------------------------------ post: HDR, mirror floor, bloom, filmic */
const quadScene=new T.Scene(),quadCam=new T.OrthographicCamera(-1,1,1,-1,0,1),quad=new T.Mesh(new T.PlaneGeometry(2,2));
quad.frustumCulled=false;quadScene.add(quad);
const QV='varying vec2 vUv;void main(){vUv=uv;gl_Position=vec4(position.xy,0.,1.);}';
const passMat=(fs,uniforms)=>new T.ShaderMaterial({uniforms,vertexShader:QV,fragmentShader:fs,depthTest:false,depthWrite:false});
const still=new T.WebGLRenderTarget(1,1,{type:T.HalfFloatType,samples:4});
const movingView=new T.WebGLRenderTarget(1,1,{type:T.HalfFloatType});
let hdr=still;
const mirror=new T.WebGLRenderTarget(1,1,{type:T.HalfFloatType,generateMipmaps:true,minFilter:T.LinearMipmapLinearFilter});
U.mirror.value=mirror.texture;
const bloomDown=[],bloomUp=[];
for(let i=0;i<4;i++){bloomDown.push(new T.WebGLRenderTarget(1,1,{type:T.HalfFloatType}));bloomUp.push(new T.WebGLRenderTarget(1,1,{type:T.HalfFloatType}))}
const prefilter=passMat(`uniform sampler2D src;uniform vec2 texel;uniform float knee;varying vec2 vUv;
void main(){vec3 c=(texture2D(src,vUv+texel*vec2(-1.,-1.)).rgb+texture2D(src,vUv+texel*vec2(1.,-1.)).rgb+texture2D(src,vUv+texel*vec2(-1.,1.)).rgb+texture2D(src,vUv+texel*vec2(1.,1.)).rgb)*.25;
float l=max(c.r,max(c.g,c.b));gl_FragColor=vec4(c*smoothstep(knee*.5,knee*2.,l),1.);}`,{src:{value:null},texel:{value:new T.Vector2()},knee:{value:.35}});
const down=passMat(`uniform sampler2D src;uniform vec2 texel;varying vec2 vUv;
void main(){vec3 c=texture2D(src,vUv).rgb*4.;c+=texture2D(src,vUv+texel*vec2(-1.,-1.)).rgb+texture2D(src,vUv+texel*vec2(1.,-1.)).rgb+texture2D(src,vUv+texel*vec2(-1.,1.)).rgb+texture2D(src,vUv+texel*vec2(1.,1.)).rgb;gl_FragColor=vec4(c*.125,1.);}`,
  {src:{value:null},texel:{value:new T.Vector2()}});
const up=passMat(`uniform sampler2D src,base;uniform vec2 texel;varying vec2 vUv;
void main(){vec3 c=texture2D(src,vUv).rgb*4.;
c+=(texture2D(src,vUv+vec2(texel.x,0.)).rgb+texture2D(src,vUv-vec2(texel.x,0.)).rgb+texture2D(src,vUv+vec2(0.,texel.y)).rgb+texture2D(src,vUv-vec2(0.,texel.y)).rgb)*2.;
c+=texture2D(src,vUv+texel).rgb+texture2D(src,vUv-texel).rgb+texture2D(src,vUv+vec2(texel.x,-texel.y)).rgb+texture2D(src,vUv+vec2(-texel.x,texel.y)).rgb;
gl_FragColor=vec4(c/16.+texture2D(base,vUv).rgb,1.);}`,{src:{value:null},base:{value:null},texel:{value:new T.Vector2()}});
const finish=passMat(`uniform sampler2D src,bloom,noise;uniform float exposure,amount,fade,time;uniform vec2 res;varying vec2 vUv;
vec3 aces(vec3 x){return clamp((x*(2.51*x+.03))/(x*(2.43*x+.59)+.14),0.,1.);}
void main(){
  vec3 c=texture2D(src,vUv).rgb+texture2D(bloom,vUv).rgb*amount;
  vec2 q=vUv-.5;q.x*=res.x/res.y;
  c*=exposure*(1.-.38*smoothstep(.2,1.,length(q)));
  c=aces(c);
  c=mix(c*12.92,1.055*pow(c,vec3(1./2.4))-.055,step(.0031308,c));
  c+=(texture2D(noise,gl_FragCoord.xy/256.+fract(time*vec2(.37,.71))).r-.5)*.008;
  gl_FragColor=vec4(c*fade,1.);
}`,{src:{value:hdr.texture},bloom:{value:null},noise:{value:noiseMap},exposure:{value:3.2},amount:{value:.22},fade:{value:0},time:{value:0},res:{value:new T.Vector2()}});
function pass(mat,target){quad.material=mat;renderer.setRenderTarget(target);renderer.render(quadScene,quadCam)}
function bloom(){
  let src=hdr.texture,w=hdr.width,h=hdr.height;
  for(let i=0;i<bloomDown.length;i++){
    const m=i?down:prefilter;m.uniforms.src.value=src;m.uniforms.texel.value.set(1/w,1/h);
    pass(m,bloomDown[i]);src=bloomDown[i].texture;w=bloomDown[i].width;h=bloomDown[i].height;
  }
  let acc=bloomDown[bloomDown.length-1].texture;
  for(let i=bloomDown.length-2;i>=0;i--){
    const lo=bloomDown[i+1];up.uniforms.src.value=acc;up.uniforms.base.value=bloomDown[i].texture;
    up.uniforms.texel.value.set(1/lo.width,1/lo.height);pass(up,bloomUp[i]);acc=bloomUp[i].texture;
  }
  return acc;
}

/* ------------------------------------------------------------ light levels */
// The balance between the hall and its windows, in one place (linear values, before exposure).
const LOOK={exposure:2.85,bloom:.115,knee:.39,portal:.31,key:.62,rim:.34,fill:.038,amb:.008,cap:.42,glass:.27,spot:86,wash:5,cove:.49,ends:.5,ambient:3.15,wall:1.2,frame:1.15,stone:1.05};
function applyLook(o){
  Object.assign(LOOK,o);
  for(const w of works){
    U.pL.value[w.id].set(1,.9,.78).multiplyScalar(.05*LOOK.portal);   // the lit statue's faint spill into the hall
    U.sL.value[w.id].set(1,.74,.5).multiplyScalar(LOOK.spot);
  }
  for(const w of works){   // the statues: one hard key, a cool rim, and very little else
    const l=w.lit;
    l.keyC.value.setRGB(1,.81,.58).multiplyScalar(LOOK.key);
    l.rimC.value.setRGB(.72,.8,1).multiplyScalar(LOOK.rim);
    if(w.id===1){
      l.keyC.value.setRGB(.21,.32,.51);
      l.rimC.value.setRGB(.84,.55,.29);
    }
    l.fillC.value.setRGB(.8,.86,1).multiplyScalar(w.id===4 ? .09:LOOK.fill);l.ambC.value.setRGB(1,.98,.95).multiplyScalar(LOOK.amb);
  }
  for(const i of [12,13])U.sL.value[i].set(1,.74,.5).multiplyScalar(LOOK.wash);
  U.aL.value[0].set(1,.6,.32).multiplyScalar(LOOK.cove);U.aL.value[1].copy(U.aL.value[0]);
  U.aL.value[2].set(1,.6,.32).multiplyScalar(LOOK.ends);U.aL.value[3].copy(U.aL.value[2]);
  U.skyAmb.value.setRGB(.0021,.003,.0045).multiplyScalar(LOOK.ambient);
  U.groundAmb.value.setRGB(.0015,.0015,.0019).multiplyScalar(LOOK.ambient);
  U.capL.value.setRGB(.53,.66,1).multiplyScalar(LOOK.cap);U.glassGain.value=LOOK.glass;
  U.portalGain.value=LOOK.portal;U.wallGain.value=LOOK.wall;U.frameGain.value=LOOK.frame;U.stoneGain.value=LOOK.stone;
  finish.uniforms.exposure.value=LOOK.exposure;finish.uniforms.amount.value=LOOK.bloom;prefilter.uniforms.knee.value=LOOK.knee;
}
applyLook();

/* ------------------------------------------------------------ windows onto the realms */
const tmp=new T.Vector3(),hallFrustum=new T.Frustum(),mirrorFrustum=new T.Frustum(),pm=new T.Matrix4();
const reflected=new T.PerspectiveCamera();
let tanV=.6;
// Fit the projected silhouette, including outstretched arms and wings. A 3D box
// wastes much of the narrow opening on the diagonal poses.
const clipFromModel=new T.Matrix4(),angles=new T.Euler();
// Coordinates in the scan, in units of figure height. Track the anatomy of
// each pose, including the raised wing of Nike and the centre of the Laocoön.
const marks=[
  // foot x, upper x/y/z, ending azimuth
  [-.04,-.013,.91, .066, .31], [ .02, .004,.89,-.07, .52],
  [ .01,-.053,.93, .097,-.19], [-.01,-.02, .78, .01,1.06],
  [ .01, .215,.79, .052, .96], [-.10,-.018,.90,-.03,-.67],
  [-.05,-.104,.80, .047,-1.04], [-.09,-.15, .92, .11,-.36],
  [   0, .023,.88,-.016,-.34], [   0,-.02, .93,-.06,-.46],
  [-.08,-.035,.92, .11, .45], [   0,-.004,.93,-.01,-.34]
];
const lens=studioCamera(),sight=V(0,0,0),screenMark=V(0,0,0);
function trackFigure(w,o,eye){
  const [foot,x,y,z]=marks[w.id],h=w.H;
  const d=h*(.73-(w.id===3||w.id===6 ? .025:.18)*o.lift);
  // The discus thrower looks down, Laocoön looks up.
  const level=y+(w.id===4?-.39:w.id===6 ? .29:-.13);
  // Walk at eye height, tilt upwards, then crane into a three-quarter portrait.
  lens.position.set(d*Math.sin(o.yaw),BASE_Y+EYE+(h*level-EYE)*o.lift,d*Math.cos(o.yaw)-STATUE_Z);
  sight.set(h*T.MathUtils.lerp(foot,x,o.gaze),BASE_Y+h*T.MathUtils.lerp(.235,y-.07,o.gaze),h*z*o.gaze-STATUE_Z);
  lens.position.x+=h*x*o.gaze;
  lens.position.z+=h*z*o.gaze;
  lens.lookAt(sight);
  lens.aspect=OW/OH;
  lens.fov=53-6*o.gaze-4*o.lift;
  lens.updateProjectionMatrix();
  // Keep the point of interest on a smooth screen path during the pullback.
  if(o.shot<1)screenMark.copy(sight).project(eye).multiplyScalar(1-o.shot);
  eye.position.lerp(lens.position,o.shot);
  eye.quaternion.slerp(lens.quaternion,o.shot);
  for(const i of [0,5,8,9]){
    const m=eye.projectionMatrix.elements;
    m[i]=T.MathUtils.lerp(m[i],lens.projectionMatrix.elements[i],o.shot);
  }
  eye.updateMatrixWorld();
  if(o.shot<1){
    sight.project(eye);
    eye.projectionMatrix.elements[8]+=sight.x-screenMark.x;
    eye.projectionMatrix.elements[9]+=sight.y-screenMark.y;
  }
  w.model.worldToLocal(w.lit.eye.value.copy(eye.position));
}
function placeEye(w,x,o=ZERO,eye=w.eye){
  if(o.shot===1){
    trackFigure(w,o,eye);
    eye.projectionMatrixInverse.copy(eye.projectionMatrix).invert();
    return;
  }
  const n=.1;
  // Start at the foot of the sculpture. Orbit about the figure, with the lens
  // aimed up and the silhouette fitted after the perspective transformation.
  const radius=w.H*.845;
  const z=radius-STATUE_Z,y=w.pivot.y;
  const rise=Math.asin((w.H*.5-EYE)/radius);
  const distance=1-.3*o.zoom;
  const tilt=Math.asin(clamp((BASE_Y-.25-w.pivot.y)/(radius*distance),-1,1));
  eye.quaternion.setFromEuler(angles.set(-Math.max(tilt,o.pitch-rise),o.yaw,0,'YXZ'));
  eye.position.set(x,y,z).sub(w.pivot).multiplyScalar(distance).applyQuaternion(eye.quaternion).add(w.pivot);
  // Shift the lens up from a low viewpoint to keep the upper body imposing.
  eye.rotateX(-.33*(1-T.MathUtils.smoothstep(o.pitch,0,.59)));
  eye.updateMatrixWorld();
  eye.projectionMatrix.makePerspective((-OW/2-x)*n/z,(OW/2-x)*n/z,(OH/2-y)*n/z,(-OH/2-y)*n/z,n,200);
  w.model.worldToLocal(w.lit.eye.value.copy(eye.position));

  const m=clipFromModel.multiplyMatrices(eye.projectionMatrix,eye.matrixWorldInverse).multiply(w.model.matrixWorld).elements;
  const p=w.model.children[0].geometry.attributes.position.array;
  let left=Infinity,right=-Infinity,bottom=Infinity,top=-Infinity;
  for(let i=0;i<p.length;i+=3){
    const a=p[i],b=p[i+1],c=p[i+2],d=m[3]*a+m[7]*b+m[11]*c+m[15];
    const u=(m[0]*a+m[4]*b+m[8]*c+m[12])/d,v=(m[1]*a+m[5]*b+m[9]*c+m[13])/d;
    left=Math.min(left,u);right=Math.max(right,u);bottom=Math.min(bottom,v);top=Math.max(top,v);
  }
  const scale=Math.min(1.36*distance,1.79/(right-left),1.74/(top-bottom));
  const halfW=(right-left)*scale*.5,halfH=(top-bottom)*scale*.5;
  const zoom=1/(1-o.zoom);
  // Leave some parallax in the lateral views. Constrain detail panning to the artwork.
  const cx=clamp((left+right)*scale*.24,halfW-.9,.9-halfW);
  const cy=clamp((top+bottom)*scale*.06-.045,halfH-.86,.9-halfH);
  const sx=Math.min(halfW*.8,Math.max(0,o.zoom)+.9-halfW);
  const sy=Math.min(halfH*.8,Math.max(0,o.zoom)+.9-halfH);
  const px=clamp(2*o.px/OW,cx-sx,cx+sx);
  const py=clamp(2*o.py/OH,cy-sy,cy+sy);
  const proj=eye.projectionMatrix.elements;
  proj[0]*=scale*zoom;proj[5]*=scale*zoom;
  proj[8]=(proj[8]*scale+(left+right)*scale*.5-cx+px)*zoom;
  proj[9]=(proj[9]*scale+(top+bottom)*scale*.5-cy+py)*zoom;
  if(o.shot)trackFigure(w,o,eye);
  eye.projectionMatrixInverse.copy(eye.projectionMatrix).invert();
}
function renderWindow(w){
  placeEye(w,w.parallax,w.orbit);
  renderer.setRenderTarget(w.rt);renderer.render(w.realm,w.eye);
  w.last.copy(camera.position);
}
function renderWindows(moving,ease){
  let fading=false;
  for(const w of works){
    const focus=selected===w;
    w.focus=settle(w.focus,focus?1:0,ease,.001);
    const u=w.portal.material.uniforms;
    u.focus.value=w.focus;
    if(w.focus!==(focus?1:0))fading=true;
    if(!hallFrustum.intersectsObject(w.portal)&&!mirrorFrustum.intersectsObject(w.portal))continue;
    const e=tmp.copy(camera.position).sub(w.C),z=e.dot(w.N);
    if(z<.2)continue;
    const along=e.dot(w.X),x=Math.abs(along),parallax=.74*Math.tanh(along*.14);
    const light=w.portal.material.uniforms.brightness;
    const level=selected?(focus?1:.065):clamp(23/Math.max(20,x),.35,1)**1.35;
    light.value=settle(light.value,level,ease,.002);
    if(light.value!==level)fading=true;
    // Distant frames shift by less than a pixel over short steps. Refresh all at rest.
    const d=Math.hypot(z,Math.max(0,x-OW/2));
    const threshold=moving&&!focus?Math.max(0,d-10)*.068:0;
    if(moving&&w.size&&!(focus&&orbitChanged)&&w.last.distanceToSquared(camera.position)<=threshold*threshold)continue;
    const px=OH*hdr.height/(2*tanV*d);
    const want=clamp(Math.ceil(px*(moving?1.15:2)/128)*128,256,
      Math.min(renderer.capabilities.maxTextureSize,focus?3072:moving?1280:2048));
    if(!w.size||want>w.size*(moving?1.35:1)||want<w.size*.55){
      w.size=want;w.rt.setSize(want/2,want);
    }else if(w.last.x!==Infinity&&!(focus&&orbitChanged)&&Math.abs(parallax-w.parallax)<.0004)continue;
    w.parallax=parallax;
    renderWindow(w);
  }
  return fading;
}

// Collection thumbnails, rendered from the statues themselves the first time the collection opens.
async function makeThumbs(){
  const eye=studioCamera();
  const W=384,H=Math.round(W*OH/OW),src=new T.WebGLRenderTarget(W,H,{type:T.HalfFloatType,samples:4}),out=new T.WebGLRenderTarget(W,H);
  const tone=passMat(`uniform sampler2D src;uniform float exposure;varying vec2 vUv;
vec3 aces(vec3 x){return clamp((x*(2.51*x+.03))/(x*(2.43*x+.59)+.14),0.,1.);}
void main(){vec3 c=aces(texture2D(src,vUv).rgb*exposure);gl_FragColor=vec4(mix(c*12.92,1.055*pow(c,vec3(1./2.4))-.055,step(.0031308,c)),1.);}`,
    {src:{value:src.texture},exposure:{value:LOOK.exposure*LOOK.portal}});
  const px=new Uint8Array(W*H*4),cv=document.createElement('canvas');cv.width=W;cv.height=H;
  const g2=cv.getContext('2d'),img=g2.createImageData(W,H);
  for(const w of works){
    if(w.thumb.style.backgroundImage)continue;
    await new Promise(requestAnimationFrame);
    if(!dialog.open)break;
    placeEye(w,0,ZERO,eye);
    renderer.setRenderTarget(src);renderer.render(w.realm,eye);pass(tone,out);
    renderer.readRenderTargetPixels(out,0,0,W,H,px);
    for(let y=0;y<H;y++)img.data.set(px.subarray((H-1-y)*W*4,(H-y)*W*4),y*W*4);
    g2.putImageData(img,0,0);
    w.thumb.style.backgroundImage='url('+cv.toDataURL('image/jpeg',.95)+')';
  }
  renderer.setRenderTarget(null);src.dispose();out.dispose();tone.dispose();
}

/* ------------------------------------------------------------ interaction */
let stop=0,selected=null,yaw=0,pitch=.308,drag=null,free=false;
const target=new T.Vector3(),ray=new T.Raycaster(),dialog=$('dialog');
camera.position.set(0,EYE,0);camera.rotation.order='YXZ';camera.rotation.x=pitch;
const pad=n=>String(n).padStart(2,'0');
// Keep a high-resolution target for the still room. During travel use a smaller
// persistent target so pointer motion never triggers framebuffer reallocation.
let cached=false,orbitChanged=false,lastMirror=-Infinity;
function resize(){
  cached=false;
  const w=innerWidth,h=innerHeight;
  const dpr=Math.min(Math.max(1.35,devicePixelRatio||1),3,Math.sqrt(5.2e6/(w*h)));
  renderer.setPixelRatio(dpr);renderer.setSize(w,h,false);
  const W=canvas.width,H=canvas.height;
  const samples=W*H>2.25e6?0:2;
  if(still.samples!==samples){still.samples=samples;still.dispose()}
  still.setSize(W,H);
  const scale=Math.min(1,Math.sqrt(980000/(W*H)));
  movingView.setSize(Math.round(W*scale),Math.round(H*scale));
  mirror.setSize(Math.ceil(W/3),Math.ceil(H/3));lastMirror=-Infinity;U.res.value.set(W,H);finish.uniforms.res.value.set(W,H);
  for(let i=0;i<bloomDown.length;i++){
    const bw=Math.max(1,W>>(i+2)),bh=Math.max(1,H>>(i+2));bloomDown[i].setSize(bw,bh);bloomUp[i].setSize(bw,bh);
  }
  camera.aspect=w/h;
  stops[0]=-T.MathUtils.smoothstep(camera.aspect,.55,1.45)*1.45-4.7;
  tanV=Math.min(1.38,Math.max(.675,1.08/camera.aspect));
  camera.fov=2*Math.atan(tanV)*180/PI;camera.updateProjectionMatrix();
}
onresize=resize;resize();camera.position.z=-stops[0];
function hud(){
  const idx=selected?selected.id:stop,count=selected?works.length:stops.length;
  $('h1').textContent=selected?selected.title:'';
  $('#number').textContent=pad(idx+1);$('#total').textContent=pad(count);
  $('.line i').style.width=100*(idx+1)/count+'%';
  $('#prev').disabled=!idx;$('#next').disabled=idx===count-1;
  $('#back').hidden=!selected;
  $('#replay').hidden=!selected;
  $('#step').hidden=!!selected||stop===stops.length-1||Math.cos(yaw)<.8||Math.abs(pitch)>.32;
  $('#end').hidden=!!selected||stop!==stops.length-1||Math.cos(yaw)<.8;
}
function turnTo(angle){yaw=angle+2*PI*Math.round((camera.rotation.y-angle)/(2*PI))}
function resetView(){
  if(!selected)return;
  spin.set(0,0);
  Object.assign(selected.aim,ZERO);Object.assign(selected.orbit,ZERO);
  if(selected.size>1536){selected.rt.dispose();selected.size=0}
  selected.last.x=Infinity;cached=false;
}
function walk(n,reset=false){
  stopTour();cached=false;
  resetView();
  const leaving=!!selected;
  selected=null;stop=clamp(n,0,stops.length-1);
  if(reset||leaving||!stop||stop===stops.length-1){
    turnTo(0);pitch=!stop ? .308 : stop===stops.length-1 ? .91 : .245;
  }
  free=false;hud();
}
function inspect(id,gliding=false){
  if(!gliding)stopTour();
  resetView();selected=works[id];stop=selected.stop;selected.last.x=Infinity;cached=false;
  turnTo(-selected.s*PI/2);pitch=0;hud();
  if(!gliding&&!paused&&!reduced.matches)playShot(true);
}
function move(dir){
  stopTour();
  if(selected){const next=works[selected.id+dir];if(next)inspect(next.id)}
  else walk(stop+dir);
}
$('#replay').onclick=()=>{if(selected){paused=false;motionState();playShot(true)}};
$('#home').onclick=()=>walk(0,true);
$('#leftWork').onclick=()=>inspect(10);$('#rightWork').onclick=()=>inspect(11);
$('#prev').onclick=()=>move(-1);$('#next').onclick=()=>move(1);
$('#back').onclick=()=>walk(stop);$('#step').onclick=()=>walk(stop+1,true);
let loadingThumbs=false,statuesLoaded=false;
function showThumbs(){
  if(!dialog.open||loadingThumbs||!statuesLoaded||works.every(w=>w.thumb.style.backgroundImage))return;
  loadingThumbs=true;
  makeThumbs().finally(()=>{loadingThumbs=false});
}

$('#collection').onclick=()=>{
  stopTour();keys.clear();dialog.showModal();showThumbs();
};$('#close').onclick=()=>dialog.close();
dialog.onclick=e=>{if(e.target===dialog)dialog.close()};
for(const w of works){
  const btn=document.createElement('button'),thumb=document.createElement('span');
  w.thumb=thumb;btn.title=w.credit;
  btn.append(thumb,w.title);btn.onclick=()=>{dialog.close();inspect(w.id)};$('#list').append(btn);
  const link=document.createElement('a');link.href=ART.statues[w.id].source;link.textContent=w.title;
  const li=document.createElement('li');li.append(link,' — '+w.credit);$('#credits').append(li);
}
function hit(e){
  ray.setFromCamera(new T.Vector2(e.clientX/innerWidth*2-1,1-e.clientY/innerHeight*2),camera);
  return ray.intersectObjects(pickable,false)[0]?.object.userData.id;
}
const touches=new Map(),keys=new Set(),spin=new T.Vector2(),pointer=new T.Vector2();
function travel(right,up,forward){
  if(!free){target.copy(camera.position);free=true}
  target.x=clamp(target.x+right*Math.cos(yaw)-forward*Math.sin(yaw),-HALF+2.7,HALF-2.7);
  target.y=clamp(target.y+up,.55,WIN_LO);
  target.z=clamp(target.z-right*Math.sin(yaw)-forward*Math.cos(yaw),Z_FAR+1,Z_REAR-.25);
  const i=stops.reduce((best,d,j)=>Math.abs(d+target.z)<Math.abs(stops[best]+target.z)?j:best,0);
  if(i!==stop){stop=i;hud()}
}
function framePoint(x,y){
  ray.setFromCamera(pointer.set(2*x/innerWidth-1,1-2*y/innerHeight),camera);
  return ray.intersectObject(selected.portal,false)[0]?.uv;
}
function pan(dx,dy){
  if(!selected){travel(-dx*12/innerHeight,dy*12/innerHeight,0);return}
  const a=selected.aim,h=selected.H;
  const scale=(1-a.zoom)*2*tanV*camera.position.distanceTo(selected.C)/innerHeight;
  a.px=clamp(a.px-dx*scale,-h*.34,h*.34);a.py=clamp(a.py+dy*scale,-h*.5,h*.5);
}
function zoomBy(f,uv){
  const a=selected.aim,h=selected.H,old=a.zoom;
  a.zoom=clamp(1-(1-old)*Math.exp(-f*.15),-.32,.59);
  const span=a.zoom-old;
  if(uv){
    a.px=clamp(a.px+(uv.x-.5)*span*OW,-h*.34,h*.34);
    a.py=clamp(a.py+(uv.y-.5)*span*OH,-h*.5,h*.5);
  }
  if(a.zoom<old){
    const keep=clamp(a.zoom/Math.max(.001,old),0,1);
    a.px*=keep;a.py*=keep;
  }
}
function fingers(){
  const [a,b]=touches.values();
  return {x:(a.x+b.x)/2,y:(a.y+b.y)/2,d:Math.max(1,Math.hypot(a.x-b.x,a.y-b.y))};
}
canvas.oncontextmenu=e=>e.preventDefault();
canvas.onpointerdown=e=>{
  stopTour();
  canvas.setPointerCapture(e.pointerId);
  spin.set(0,0);
  touches.set(e.pointerId,{x:e.clientX,y:e.clientY});
  if(touches.size===2){
    const p=fingers();
    drag={pinch:p,outside:selected&&!framePoint(p.x,p.y),moved:true};return;
  }
  if(!e.isPrimary)return;
  drag={x:e.clientX,y:e.clientY,pan:e.button!==0||e.shiftKey,moved:false,time:e.timeStamp,
    outside:selected&&!framePoint(e.clientX,e.clientY)};
  if(!drag.outside)canvas.style.cursor='grabbing';
};
canvas.onpointermove=e=>{
  if(!drag){
    canvas.style.cursor=selected?(framePoint(e.clientX,e.clientY)?'grab':'default'):hit(e)!=null?'pointer':'grab';return;
  }
  if(!touches.has(e.pointerId))return;
  touches.set(e.pointerId,{x:e.clientX,y:e.clientY});
  if(drag.pinch){
    if(touches.size!==2||drag.outside)return;
    const a=drag.pinch,b=fingers(),f=Math.log(b.d/a.d);
    pan(b.x-a.x,b.y-a.y);
    if(selected)zoomBy(f/.15,framePoint(b.x,b.y));else travel(0,0,f*8);
    drag.pinch=b;return;
  }
  const dx=e.clientX-drag.x,dy=e.clientY-drag.y;
  if(Math.hypot(dx,dy)<4&&!drag.moved)return;
  drag.moved=true;drag.x=e.clientX;drag.y=e.clientY;
  if(drag.outside)return;
  if(drag.pan){pan(dx,dy);return}
  if(selected){
    const a=selected.aim;
    const ax=-dx*2.6/Math.min(innerWidth*.8,innerHeight*.4),ay=dy*1.9/innerHeight;
    a.yaw+=ax;a.pitch=clamp(a.pitch+ay,-.36,1.18);
    const dt=Math.max(8,e.timeStamp-drag.time)/1000;
    spin.x+=.5*(clamp(ax/dt,-6,6)-spin.x);spin.y+=.5*(clamp(ay/dt,-3,3)-spin.y);
    drag.time=e.timeStamp;
  }else{
    yaw+=dx*3/Math.min(innerWidth,870);
    pitch=clamp(pitch+dy*.002,-1.4,1.5);
    $('#step').hidden=stop===stops.length-1||Math.cos(yaw)<.8||Math.abs(pitch)>.32;
    $('#end').hidden=stop!==stops.length-1||Math.cos(yaw)<.8;
  }
};
canvas.onpointercancel=()=>{touches.clear();drag=null;spin.set(0,0);canvas.style.cursor='grab'};
canvas.onpointerup=e=>{
  touches.delete(e.pointerId);
  if(touches.size||!drag)return;
  if(e.timeStamp-drag.time>70||reduced.matches||paused)spin.set(0,0);
  const click=!drag.moved&&!drag.pan,outside=drag.outside;drag=null;canvas.style.cursor='grab';
  if(!click)return;
  if(selected){if(outside)walk(stop);return}
  const id=hit(e);
  if(id!=null)inspect(id);
  else if(Math.abs(Math.cos(yaw))>.35)move(Math.sign(Math.cos(yaw)));
};
let lastWheel=-500;
canvas.onwheel=e=>{
  stopTour();e.preventDefault();
  if(selected){
    const uv=framePoint(e.clientX,e.clientY);
    if(uv)zoomBy(-clamp(e.deltaY/(e.deltaMode?3:100),-2,2),uv);
  }else if(Math.abs(e.deltaY)>5&&performance.now()-lastWheel>470){lastWheel=performance.now();move(Math.sign(e.deltaY))}
};
canvas.ondblclick=e=>{if(selected&&framePoint(e.clientX,e.clientY))resetView()};
function steer(dt){
  if(!keys.size||dialog.open)return;
  const axis=(p,n)=>Number(keys.has(p))-Number(keys.has(n));
  const x=axis('d','a'),y=axis('e','q'),z=axis('w','s');
  if(!selected){travel(x*dt*10,y*dt*8,z*dt*10);return}
  spin.set(0,0);
  const a=selected.aim;
  a.yaw-=x*dt*1.8;a.pitch=clamp(a.pitch+y*dt*1.2,-.36,1.18);
  if(z)zoomBy(z*dt*6);
}
onblur=()=>{keys.clear();canvas.onpointercancel()};
onkeyup=e=>keys.delete(e.key.toLowerCase());
onkeydown=e=>{
  if(dialog.open||e.ctrlKey||e.altKey||e.metaKey)return;
  const k=e.key.toLowerCase();
  if(k==='c'){if(!e.repeat)toggleTour();e.preventDefault();return}
  if(tour&&(/^[wasdqer+=_-]$/.test(k)||k.startsWith('arrow')||k==='escape'))stopTour();
  if(e.key==='Escape')walk(stop,true);
  else if(e.key==='ArrowUp')move(1);
  else if(e.key==='ArrowDown')move(-1);
  else if(/^[wasdqe]$/.test(k)){if(!e.repeat){keys.add(k);steer(.035)}}
  else if(selected&&['+','=','-','_'].includes(k))zoomBy(k==='+'||k==='='?1:-1);
  else if(k==='r'){if(selected){resetView();hud()}else walk(stop,true)}
  else if(['ArrowLeft','ArrowRight'].includes(e.key)){
    const dir=e.key==='ArrowLeft'?1:-1;
    if(selected)move(-dir);else{yaw+=dir*PI/8;hud()}
  }else return;
  e.preventDefault();
};
// Run one shot after selecting a sculpture. C continues through the collection.
const SHOT_SECONDS=14;
let tour=null;
function stopTour(){
  if(!tour)return;
  tour=null;
  $('#tour').setAttribute('aria-pressed','false');
  $('#tour').title='Sinematik tur (C)';
}
function playShot(single){
  const from={...selected.orbit,yaw:Math.atan2(Math.sin(selected.orbit.yaw),Math.cos(selected.orbit.yaw))};
  spin.set(0,0);
  Object.assign(selected.orbit,from);
  tour={t:0,single,same:true,duration:Object.values(from).some(Boolean)?1.25:0,from};
}
function beginShot(id){
  if(selected===works[id]){playShot(false);return}
  inspect(id,true);
  const start=camera.rotation.y;
  if(Math.abs(Math.abs(yaw-start)-PI)<.01&&Math.cos((yaw+start)/2)<0)yaw+=yaw>start?-2*PI:2*PI;
  tour={t:0,same:false,duration:reduced.matches?0:3.4,start,pitch:camera.rotation.x,pos:camera.position.clone(),from:ZERO};
}
function toggleTour(){
  if(!ready)return;
  if(tour&&!tour.single){
    if(tour.t<tour.duration&&!tour.same){
      resetView();selected=null;free=true;target.copy(camera.position);
      yaw=camera.rotation.y;pitch=camera.rotation.x;hud();
    }
    stopTour();return;
  }
  keys.clear();spin.set(0,0);
  if(tour)tour.single=false;
  else{
    const facing=cached||free?hit({clientX:innerWidth/2,clientY:innerHeight/2}):null;
    beginShot(selected?.id??facing??Math.max(0,Math.floor(stop/2)*2+(Math.sin(yaw)<-.1?1:0)));
  }
  paused=false;motionState();
  $('#tour').setAttribute('aria-pressed','true');
  $('#tour').title='Turu durdur (C)';
}
$('#tour').onclick=toggleTour;
const smooth=t=>t*t*t*(10+t*(6*t-15));
function shotPose(w,t){
  const ramp=(a,b)=>smooth(clamp((t-a)/(b-a),0,1));
  const end=marks[w.id][4],release=1-ramp(10.1,SHOT_SECONDS);
  const a=w.aim;
  a.shot=ramp(0,2.8)*release;
  a.yaw=(-Math.sign(end)*.33*ramp(0,3.4)+(end+Math.sign(end)*.33)*ramp(2.4,10.95))*release;
  a.gaze=ramp(2.2,8.15);
  a.lift=ramp(5.3,10.3);
  a.pitch=a.zoom=a.px=a.py=0;
}
function advanceTour(dt){
  if(paused||dialog.open||document.hidden)return;
  if(tour.same&&tour.t===0&&!cached)return;
  tour.t+=dt;
  const time=tour.t-tour.duration;
  const a=selected.aim;
  if(time>=SHOT_SECONDS){
    Object.assign(a,ZERO);
    if(tour.single||selected.id===works.length-1)stopTour();
    else beginShot(selected.id+1);
  }else if(time<0){
    const mix=1-smooth(tour.t/tour.duration);
    for(const k in ZERO)a[k]=tour.from[k]*mix;
  }else shotPose(selected,time);
}
function glide(){
  const t=tour.duration?smooth(Math.min(1,tour.t/tour.duration)):1;
  if(t===1){camera.position.copy(target);camera.rotation.set(pitch,yaw,0,'YXZ');return}
  camera.position.lerpVectors(tour.pos,target,t);
  if(!tour.same)camera.position.x*=1-.38*Math.sin(PI*t);
  camera.rotation.y=T.MathUtils.lerp(tour.start,yaw,t);
  camera.rotation.x=T.MathUtils.lerp(tour.pitch,pitch,t)+(tour.same?0:.065*Math.sin(PI*t));
}
let idleTimer;
function wake(){
  document.body.classList.remove('idle');
  clearTimeout(idleTimer);
  idleTimer=setTimeout(()=>document.body.classList.add('idle'),2800);
}
for(const event of ['pointerdown','pointermove','keydown','wheel','focusin'])addEventListener(event,wake,{passive:true});
wake();
$('#full').hidden=!document.fullscreenEnabled;
$('#full').onclick=()=>document.fullscreenElement?document.exitFullscreen():document.documentElement.requestFullscreen();
// A slow D-major processional. Render once, folding the last reverb tails into the opening.
async function processional(){
  const rate=24000,bar=6,period=bar*8,frames=period*rate;
  const ctx=new OfflineAudioContext(2,frames+rate*10,rate);
  const hall=ctx.createConvolver(),impulse=ctx.createBuffer(2,rate*3.6,rate);
  for(let ch=0;ch<2;ch++){
    const data=impulse.getChannelData(ch);
    for(let i=640;i<data.length;i++)data[i]=(2*Math.random()-1)*Math.exp(-6*i/data.length);
  }
  hall.buffer=impulse;
  const wet=ctx.createGain();wet.gain.value=.58;hall.connect(wet).connect(ctx.destination);
  const organ=ctx.createPeriodicWave(new Float32Array(7),new Float32Array([0,1,.23,.095,.028,.018,.012]));
  function voice(midi,start,level,pan,chime=false){
    const osc=ctx.createOscillator(),env=ctx.createGain(),stereo=ctx.createStereoPanner();
    const hz=440*2**((midi-69)/12);
    if(!chime)osc.setPeriodicWave(organ);
    osc.frequency.setValueAtTime(hz,start);
    osc.frequency.linearRampToValueAtTime(hz*(1+.001*pan),start+bar);
    stereo.pan.value=pan;
    const g=env.gain;
    g.setValueAtTime(0,start);
    g.linearRampToValueAtTime(level,start+(chime ? .024:1.45));
    if(chime)g.exponentialRampToValueAtTime(.00001,start+3.8);
    else g.linearRampToValueAtTime(level*.82,start+4.2);
    g.linearRampToValueAtTime(0,start+(chime?4:7.6));
    osc.connect(env).connect(stereo);stereo.connect(ctx.destination);stereo.connect(hall);
    osc.start(start);osc.stop(start+(chime?4:7.6));
  }
  const chords=[
    [50,57,62,66,69],[55,59,62,66,67],[54,57,62,66,69],[52,57,61,64,69],
    [55,59,62,67,71],[54,57,62,66,69],[52,59,62,64,67],[57,61,64,69,73]
  ];
  const melody=[[74,76,78],[79,78,74],[73,74,78],[76,73,69],[71,74,79],[78,74,69],[67,71,76],[74,73,69]];
  chords.forEach((chord,i)=>{
    chord.forEach((note,j)=>voice(note,i*bar+j*.09,[.022,.018,.022,.018,.013][j],[-.12,.38,-.34,.18,-.45][j]));
    melody[i].forEach((note,j)=>{
      const at=i*bar+[.68,2.72,4.22][j],pan=.28*Math.cos(i+j);
      voice(note,at,.026,pan,true);voice(note+12,at,.004,pan,true);
    });
  });
  const mix=await ctx.startRendering();
  const loop=ctx.createBuffer(2,frames,rate);
  for(let ch=0;ch<2;ch++){
    const track=mix.getChannelData(ch),out=loop.getChannelData(ch);
    out.set(track.subarray(0,frames));
    for(let i=frames;i<track.length;i++)out[i-frames]+=track[i];
  }
  return loop;
}
let audio,volume,score;
$('#audio').onclick=async()=>{
  const button=$('#audio');
  const play=button.getAttribute('aria-pressed')!=='true';
  button.setAttribute('aria-pressed',String(play));
  try{
    if(!audio){
      audio=new AudioContext();
      volume=audio.createGain();volume.gain.value=0;volume.connect(audio.destination);
      score=processional().then(buffer=>{
        const song=audio.createBufferSource();song.buffer=buffer;song.loop=true;song.connect(volume);song.start();
      });
    }
    if(play)await audio.resume();
    await score;
    if(play!==(button.getAttribute('aria-pressed')==='true'))return;
    volume.gain.setTargetAtTime(play?1:0,audio.currentTime,play ? .4:.08);
    if(!play)setTimeout(()=>{if(button.getAttribute('aria-pressed')==='false')audio.suspend()},550);
  }catch(error){
    button.setAttribute('aria-pressed','false');console.error(error);
  }
};
let elapsed=0,paused=reduced.matches,fade=0,ready=false;
let texturesLoaded=false;
manager.onLoad=()=>{texturesLoaded=true;ready=statuesLoaded};
function failed(e){
  console.error(e);
  const status=$('#status');status.hidden=false;status.textContent='Galeri yüklenemedi.';
  const retry=document.createElement('button');retry.textContent='Yeniden dene';retry.onclick=()=>location.reload();status.append(retry);
}
statuesReady.then(()=>{statuesLoaded=true;ready=texturesLoaded;showThumbs()},failed);
function motionState(){
  $('#motion').setAttribute('aria-label',paused?'Hareketi başlat':'Hareketi duraklat');
  $('#motion').title=$('#motion').ariaLabel;
  $('#motion path').setAttribute('d',paused?'M6 4l13 8-13 8z':'M8 5v14M16 5v14');
}
$('#motion').onclick=()=>{paused=!paused;motionState()};
reduced.onchange=()=>{paused=reduced.matches;motionState()};
hud();motionState();scene.updateMatrixWorld();
function openWork(){
  const id=Number(location.hash.slice(1))-1;
  if(works[id])inspect(id);
}
onhashchange=openWork;
openWork();

/* ------------------------------------------------------------ frame loop */
function settle(v,goal,k,eps){return Math.abs(goal-v)<eps?goal:v+(goal-v)*k}
function updateOrbit(w,dt){
  const a=w.aim,o=w.orbit;
  if(!drag&&spin.lengthSq()>1e-5){
    if(paused||reduced.matches)spin.set(0,0);
    const decay=Math.exp(-dt*9);
    a.yaw+=spin.x*(1-decay)/9;
    a.pitch=clamp(a.pitch+spin.y*(1-decay)/9,-.36,1.18);
    spin.multiplyScalar(decay);
  }
  if(!tour){
    a.shot=0;
    if(!o.shot)a.gaze=a.lift=0;
  }
  const k=drag||tour||reduced.matches?1:1-Math.exp(-dt*18);
  let changed=false;
  for(const key in a)if(o[key]!==a[key]){
    const blend=!tour&&key==='shot'?1-Math.exp(-dt*5):k;
    o[key]=settle(o[key],a[key],blend,.0001);changed=true;
  }
  return changed;
}
let lastMove=-Infinity;
const lastView=new T.Matrix4();
let lastRoom=0;
function frame(){
  if(!ready){requestAnimationFrame(frame);return}
  const raw=clock.getDelta(),dt=Math.min(raw,.1),ease=reduced.matches?1:1-Math.exp(-dt*7.5);
  if(fade>=.5&&!$('#status').hidden){$('#status').hidden=true;wake()}
  if(!paused&&!dialog.open)elapsed+=dt;
  fade=Math.min(1,fade+dt/(reduced.matches ? .15 : 1.05));
  timeUniform.value=elapsed;
  if(tour)advanceTour(dt);
  steer(dt);
  if(!free)target.set(0,EYE,-stops[stop]);
  if(selected){
    const dist=clamp(Math.max((OH/2+RAIL)*1.19/tanV,(OW/2+RAIL)*1.25/(tanV*camera.aspect)),4,2*HALF-2.7);
    target.copy(selected.C).addScaledVector(selected.N,dist);
  }
  if(tour&&!tour.same)glide();
  else{
    camera.position.lerp(target,ease);
    if(camera.position.distanceToSquared(target)<1e-5)camera.position.copy(target);
    camera.rotation.y=settle(camera.rotation.y,yaw,drag&&!selected?1:ease,.00025);
    camera.rotation.x=settle(camera.rotation.x,pitch,drag&&!selected?1:ease,.00025);
  }
  camera.updateMatrixWorld();
  requestAnimationFrame(frame);
  const now=clock.elapsedTime;
  if(!lastView.equals(camera.matrixWorld)){
    lastView.copy(camera.matrixWorld);
    if(fade===1)lastMove=now;
  }
  const atRest=now-lastMove>.075;
  hdr=atRest?still:movingView;
  U.res.value.set(hdr.width,hdr.height);
  finish.uniforms.src.value=hdr.texture;
  orbitChanged=selected&&updateOrbit(selected,dt);
  if(cached&&atRest&&fade===1){
    // At rest the HDR target retains the room. Only replace the pixels behind the frame.
    if(selected){
      if(!orbitChanged)return;
      renderWindow(selected);
      renderer.setRenderTarget(hdr);
      renderer.autoClear=false;renderer.render(selected.portal,camera);renderer.autoClear=true;
    }else{
      if(paused||dialog.open||now-lastRoom<1/30)return;
      renderer.setRenderTarget(hdr);renderer.render(scene,camera);lastRoom=now;
    }
  }else{
    hallFrustum.setFromProjectionMatrix(pm.multiplyMatrices(camera.projectionMatrix,camera.matrixWorldInverse));
    reflected.copy(camera);reflected.position.y*=-1;reflected.rotation.x*=-1;reflected.updateMatrixWorld();
    mirrorFrustum.setFromProjectionMatrix(pm.multiplyMatrices(reflected.projectionMatrix,reflected.matrixWorldInverse));
    const fading=renderWindows(!atRest,ease);
    if(atRest||now-lastMirror>=1/24){
      rays.visible=shaft.visible=dust.visible=floor.visible=false;
      renderer.setRenderTarget(mirror);renderer.render(scene,reflected);
      rays.visible=shaft.visible=dust.visible=floor.visible=true;
      lastMirror=now;
    }
    renderer.setRenderTarget(hdr);renderer.render(scene,camera);
    cached=atRest&&!fading;lastRoom=now;
  }
  finish.uniforms.bloom.value=bloom();finish.uniforms.fade.value=fade;finish.uniforms.time.value=elapsed;
  pass(finish,null);
}
frame();
