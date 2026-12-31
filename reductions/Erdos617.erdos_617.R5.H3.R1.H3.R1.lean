import OMAReductions.R_Erdos617_erdos_617_R5_H3_R1

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace OMA.R_Erdos617_erdos_617_R5_H3_R1_H3_R1

def H1 : Prop :=
  ∀δ:ℝ,0.01428≤δ→46*δ≤1→∀l:Bool,∀a z T:ℝ,1.35≤a→a≤4.001→0.05≤z→z≤0.144→0≤T→T≤0.62→(l=true→a≤1.5∨z≤0.0805)→let k:=z*a;let c:=1+z-k;let g:=if l then δ*(2+T+2.8*z) else δ*(1.78+12*z+0.81*T);let v:=2.12*δ+1.18*z*z;let R:=1.044-1.625*T;let H:=R-z*(7.44-6.39*T-2.7*T*T-6.5*T*T*T);∃(s b m M Y w q:ℝ),0≤ s∧0≤ b∧0≤ m∧0≤M∧0≤Y∧0≤w∧0≤q∧∀f:ℝ,0≤f→ f≤1→∃(j p o t x y i:ℝ),0≤ j∧0≤p∧p≤t∧0 < t∧t≤1∧0≤ o∧o≤1∧0≤x∧x≤1∧0≤y∧y≤1∧0≤ i∧let u:=1+2*Y+j;let e:=t*k*(1-f);let W:=u*f+e;let A:=M+(s+b/2)*w^2*z;let C:=2*s*x+b*y;let K:=(1-p)*(0.5+0.5*o)*W+p*e;let Q:=(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-0.24999*k)-(s+b/2)*((2*w*z*q+q^2*(1-k))*c+w^2*z*R)-m*g*T-M*H+k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2-f)+C*(w*z+q*(1-k-f)))+i*f*(1-k-z-f);let D:=(u+m)*g-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y);let B:=k*((1-p)*(0.75001+0.24999*o)*W+p*e);0≤W*Q-B∧0≤W*(Q+D*T)-(B+p*u*k*g*T)∧0≤W*((m+Y)*g-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2))+K*g∧0≤W*(k*(A+v*Y-C*q)-i*f)+K*v*k∧0≤W*(A+v*u-i)-p*u*k*v

def H2 : Prop :=
  ∀δ:ℝ,0.01428≤δ→46*δ≤1→let ph:=fun u v:ℝ=>u*(1.08+(0.515+8.2*δ)*u)+v*(2.023+(1.52+11.53*δ)*u+v);∀z T Q q E d:ℝ,0 < z→z≤0.144→0≤T→T≤0.62→let g:=δ*(2+T)*(1+z)/((1-δ)*(1-0.4*z));let s:=(0.32*z+1.16*δ)*z+0.017*δ+0.429*g*T;g*T+1.9*z*z < 1.96*δ→0≤E→E≤T→q≤z→(d=0∨d=1)→((z≤2.48*δ→2*z≤Q→z≤q+g*E+d*z*s→z-q≤δ*(ph Q T-(T+q-E)*(2.023+(T+q-E))))∧(∀h X:ℝ,Q+1.625*T≤1+2*δ→z*z+δ*(1-2.31*T)*z≤δ*Q→3*z≤Q→0≤h→h+3*z≤Q→2*h≤Q→0≤q→-z+q≤X→X+(2-(2.5-0.44*d)*q)*q+(1-0.16*d)*(z^2-q^2)+2*h≤Q+q-z→z≤q+(if d=1∨z≤0.0805 then g else δ*(1.78+12*z+0.81*T))*E+(2.12*δ+1.18*z*z)*h+d*z*s→z-q≤δ*(ph Q T-ph X (T+q-E))))

def H3 : Prop :=
  ∀δ:ℝ,0.01428≤δ→46*δ≤1→let ph:=fun u v:ℝ=>u*(1.08+(0.515+8.2*δ)*u)+v*(2.023+(1.52+11.53*δ)*u+v);(∀l:Bool,∀a z T:ℝ,1.35≤a→a≤4.001→0.05≤z→z≤0.144→0≤T→T≤0.62→(l=true→a≤1.5∨z≤0.0805)→let k:=z*a;let c:=1+z-k;let g:=if l then δ*(2+T+2.8*z) else δ*(1.78+12*z+0.81*T);let v:=2.12*δ+1.18*z*z;let R:=1.044-1.625*T;let H:=R-z*(7.44-6.39*T-2.7*T*T-6.5*T*T*T);∃(s b m M Y w q:ℝ),0≤ s∧0≤ b∧0≤ m∧0≤M∧0≤Y∧0≤w∧0≤q∧∀f:ℝ,0≤f→ f≤1→∃(j p o t x y i:ℝ),0≤ j∧0≤p∧p≤t∧0 < t∧t≤1∧0≤ o∧o≤1∧0≤x∧x≤1∧0≤y∧y≤1∧0≤ i∧let u:=1+2*Y+j;let e:=t*k*(1-f);let W:=u*f+e;let A:=M+(s+b/2)*w^2*z;let C:=2*s*x+b*y;let K:=(1-p)*(0.5+0.5*o)*W+p*e;let Q:=(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-0.24999*k)-(s+b/2)*((2*w*z*q+q^2*(1-k))*c+w^2*z*R)-m*g*T-M*H+k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2-f)+C*(w*z+q*(1-k-f)))+i*f*(1-k-z-f);let D:=(u+m)*g-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y);let B:=k*((1-p)*(0.75001+0.24999*o)*W+p*e);0≤W*Q-B∧0≤W*(Q+D*T)-(B+p*u*k*g*T)∧0≤W*((m+Y)*g-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2))+K*g∧0≤W*(k*(A+v*Y-C*q)-i*f)+K*v*k∧0≤W*(A+v*u-i)-p*u*k*v)→(∀z T Q q E d:ℝ,0 < z→z≤0.144→0≤T→T≤0.62→let g:=δ*(2+T)*(1+z)/((1-δ)*(1-0.4*z));let s:=(0.32*z+1.16*δ)*z+0.017*δ+0.429*g*T;g*T+1.9*z*z < 1.96*δ→0≤E→E≤T→q≤z→(d=0∨d=1)→((z≤2.48*δ→2*z≤Q→z≤q+g*E+d*z*s→z-q≤δ*(ph Q T-(T+q-E)*(2.023+(T+q-E))))∧(∀h X:ℝ,Q+1.625*T≤1+2*δ→z*z+δ*(1-2.31*T)*z≤δ*Q→3*z≤Q→0≤h→h+3*z≤Q→2*h≤Q→0≤q→-z+q≤X→X+(2-(2.5-0.44*d)*q)*q+(1-0.16*d)*(z^2-q^2)+2*h≤Q+q-z→z≤q+(if d=1∨z≤0.0805 then g else δ*(1.78+12*z+0.81*T))*E+(2.12*δ+1.18*z*z)*h+d*z*s→z-q≤δ*(ph Q T-ph X (T+q-E)))))→∀b:ℕ,0 < b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0 < v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);q v-2*m+b+1.625*T≤1→m-b≤2*δ∧m-b≤δ*ph (q v-m) T

def H4 : Prop :=
  (∀δ:ℝ,0.01428≤δ→46*δ≤1→let ph:=fun u v:ℝ=>u*(1.08+(0.515+8.2*δ)*u)+v*(2.023+(1.52+11.53*δ)*u+v);∀b:ℕ,0 < b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0 < v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);q v-2*m+b+1.625*T≤1→m-b≤2*δ∧m-b≤δ*ph (q v-m) T)→∀(r:ℕ),46≤ r→ r < 56→∀{V:Type}[Fintype V][DecidableEq V],Fintype.card V=r^2+1→∀coloring:Sym2 V→Fin r,∃(S:Finset V)(k:Fin r),S.card=r+1∧∀u∈S,∀v∈S,u≠v→coloring s(u,v)≠k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos617_erdos_617_R5_H3_R1.H3 := by
  intro h1 h2 h3 h4
  exact h4 (fun δ ld ud => h3 δ ld ud (h1 δ ld ud) (h2 δ ld ud))

end OMA.R_Erdos617_erdos_617_R5_H3_R1_H3_R1
