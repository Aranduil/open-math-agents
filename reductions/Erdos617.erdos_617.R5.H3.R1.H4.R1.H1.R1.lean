import OMAReductions.R_Erdos617_erdos_617_R5_H3_R1_H4_R1

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace OMA.R_Erdos617_erdos_617_R5_H3_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀δ:ℝ,0.02222≤δ→δ≤0.02858→∀(a z T Q H:ℝ),1.29≤a→a≤4.001→0.035≤z→0≤T→T≤0.64→let k:=z*a;let c:=1+z-k;let er:=δ*z*(1.04+1.85*z);let vr:=2.08*δ+(2.5-1.8*T)*z*z;let bg:=δ*(2+T)*(1+δ)*(1+1.4*z);∀r:Fin 3,((r=0∧z≤0.092)∨(r=1∧a≤1.38∧z≤0.17∧T≤0.59)∨(r=2∧1.38≤a∧∃(b:ℕ)(M:ℝ),(b:ℝ)≤M∧M≤b+0.06∧3≤M∧H+M*z=Q∧0≤H∧Q≤δ*((M+T)^2-M)∧Q≤1.004-1.57*T))→∃H0:ℝ,(r=2→H≤H0)∧let e:=if r=0 then 0 else er;let g:=if r=2 then δ*(2.05+T+1.9*Q) else bg;let v:=if r=0 then 0 else vr;let R:=if r=0 then 0.185 else if r=1 then 1.014-1.57*T else Q;let h0:=if r=0 then R-2*z else if r=1 then R-z*(29.99*z+1-2.22*T) else H0;let L:=if r=2 then 0.33*δ*z*Q else 0;∃(s b m M Y w q:ℝ),0≤ s∧0≤ b∧0≤ m∧0≤M∧0≤Y∧0≤w∧0≤q∧∀f:ℝ,0≤f→ f≤1→∃(j p o t x y i:ℝ),0≤ j∧0≤p∧p≤t∧0 < t∧t≤1∧0≤ o∧o≤1∧0≤x∧x≤1∧0≤y∧y≤1∧0≤ i∧let u:=1+2*Y+j;let F:=t*k*(1-f);let W:=u*f+F;let A:=M+(s+b/2)*w^2*z;let C:=2*s*x+b*y;let K:=(1-p)*(0.5+0.5*o)*W+p*F;let P:=L+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-0.24999*k)-(s+b/2)*((2*w*z*q+q^2*(1-k+e))*c+w^2*z*R)-m*g*T-M*h0+k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2-f)+C*(w*z+q*(1-k+e-f)))+i*f*(1-k-z+2*e-f);let D:=(u+m)*g-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y);let B:=k*((1-p)*(0.75001+0.24999*o)*W+p*F);0≤W*P-B∧0≤W*(P+D*T)-(B+p*u*k*g*T)∧0≤W*((m+Y)*g-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2))+K*g∧0≤W*(k*(A+v*Y-C*q)-i*f)+K*v*k∧0≤W*(A+v*u-i)-p*u*k*v

def H2 : Prop :=
  ∀δ:ℝ,0.02222≤δ→δ≤0.02858→let ph:=fun u v:ℝ=>u*(1.062+(0.564+5.8*δ)*u)+v*(2+1.04*δ+1.7*u+v);(∀(a z T Q H:ℝ),1.29≤a→a≤4.001→0.035≤z→0≤T→T≤0.64→let k:=z*a;let c:=1+z-k;let er:=δ*z*(1.04+1.85*z);let vr:=2.08*δ+(2.5-1.8*T)*z*z;let bg:=δ*(2+T)*(1+δ)*(1+1.4*z);∀r:Fin 3,((r=0∧z≤0.092)∨(r=1∧a≤1.38∧z≤0.17∧T≤0.59)∨(r=2∧1.38≤a∧∃(b:ℕ)(M:ℝ),(b:ℝ)≤M∧M≤b+0.06∧3≤M∧H+M*z=Q∧0≤H∧Q≤δ*((M+T)^2-M)∧Q≤1.004-1.57*T))→∃H0:ℝ,(r=2→H≤H0)∧let e:=if r=0 then 0 else er;let g:=if r=2 then δ*(2.05+T+1.9*Q) else bg;let v:=if r=0 then 0 else vr;let R:=if r=0 then 0.185 else if r=1 then 1.014-1.57*T else Q;let h0:=if r=0 then R-2*z else if r=1 then R-z*(29.99*z+1-2.22*T) else H0;let L:=if r=2 then 0.33*δ*z*Q else 0;∃(s b m M Y w q:ℝ),0≤ s∧0≤ b∧0≤ m∧0≤M∧0≤Y∧0≤w∧0≤q∧∀f:ℝ,0≤f→ f≤1→∃(j p o t x y i:ℝ),0≤ j∧0≤p∧p≤t∧0 < t∧t≤1∧0≤ o∧o≤1∧0≤x∧x≤1∧0≤y∧y≤1∧0≤ i∧let u:=1+2*Y+j;let F:=t*k*(1-f);let W:=u*f+F;let A:=M+(s+b/2)*w^2*z;let C:=2*s*x+b*y;let K:=(1-p)*(0.5+0.5*o)*W+p*F;let P:=L+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-0.24999*k)-(s+b/2)*((2*w*z*q+q^2*(1-k+e))*c+w^2*z*R)-m*g*T-M*h0+k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2-f)+C*(w*z+q*(1-k+e-f)))+i*f*(1-k-z+2*e-f);let D:=(u+m)*g-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y);let B:=k*((1-p)*(0.75001+0.24999*o)*W+p*F);0≤W*P-B∧0≤W*(P+D*T)-(B+p*u*k*g*T)∧0≤W*((m+Y)*g-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2))+K*g∧0≤W*(k*(A+v*Y-C*q)-i*f)+K*v*k∧0≤W*(A+v*u-i)-p*u*k*v)→∀b:ℕ,0 < b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0 < v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);q v-2*m+b+1.57*T≤1.004→q v-m+1.57*T≤1.004→m-b≤2.08*δ∧m-b≤δ*ph (q v-m) T

theorem main : H1 → H2 → OMA.R_Erdos617_erdos_617_R5_H3_R1_H4_R1.H1 := by
  intro h1 h2 δ ld ud b pb U _ adj _ Y v t hd hs hp hl hc hpal hbox hgap m T S A E hA hE
  have h := h2 δ ld ud (h1 δ ld ud) b pb adj Y v t hd hs hp hl hc hpal hbox hgap hA hE
  exact h

end OMA.R_Erdos617_erdos_617_R5_H3_R1_H4_R1_H1_R1
