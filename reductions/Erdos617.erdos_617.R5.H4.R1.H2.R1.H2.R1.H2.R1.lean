import OMAReductions.R_Erdos617_erdos_617_R5_H4_R1_H2_R1_H2_R1

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace OMA.R_Erdos617_erdos_617_R5_H4_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀(δ z T a r:ℝ),0.04347≤δ→δ≤0.05883→0 < z→z≤0.173→0≤T→T≤0.671→3*z+1.53*T≤1.026→3*z≤δ*((3.117+T)^2-3.117)→0≤a→a≤1.1→0≤r→0.24999*a+r≤1→let G:=2+1.04*δ+T+3.6*z;z*r≤δ*G*T→δ*G*(δ+(1-a)*z)≤z*r→G*(1-a)≤r*(1.04*δ+2+T)→δ*G*G*(1-a)≤r*(δ*G*(1.04*δ+2)+z)→∃(s m:ℝ),0≤ s∧s≤0.94∧0≤ m∧∀(t w:ℝ),0≤t→t≤1→0≤w→w≤1→∃(p q x o:ℝ),0≤p∧p≤q∧0 < q∧q≤1∧0≤x∧x≤1∧0≤ o∧o≤1∧let k:=a*z;let c:=1+(1-a)*z;let sh:=q*k*(1-t);let dn:=c*t+sh;let al:=0.75001-0.5*w+o*(0.24999-0.5*w);let bk:=(a-1)*(1-s*c)+δ*(0.305+0.71*T)-δ*m*G*T+r*(1+m*z);let fe:=s*(r*(2*c+T+2*k*x)+a*x*(G*(2*(c*t)+δ*(k+T)*x)+(2*c+(k+T)*x)*w));(1-δ)*G*(dn*a*(1-p)*al+a*p*sh*(1-w)+p*k*r)≤dn*((1-δ)*G*(bk+a*(s*x*(2*c-x)+m*z*w))-fe)

def H2 : Prop :=
  (∀(δ z T a r:ℝ),0.04347≤δ→δ≤0.05883→0 < z→z≤0.173→0≤T→T≤0.671→3*z+1.53*T≤1.026→3*z≤δ*((3.117+T)^2-3.117)→0≤a→a≤1.1→0≤r→0.24999*a+r≤1→let G:=2+1.04*δ+T+3.6*z;z*r≤δ*G*T→δ*G*(δ+(1-a)*z)≤z*r→G*(1-a)≤r*(1.04*δ+2+T)→δ*G*G*(1-a)≤r*(δ*G*(1.04*δ+2)+z)→∃(s m:ℝ),0≤ s∧s≤0.94∧0≤ m∧∀(t w:ℝ),0≤t→t≤1→0≤w→w≤1→∃(p q x o:ℝ),0≤p∧p≤q∧0 < q∧q≤1∧0≤x∧x≤1∧0≤ o∧o≤1∧let k:=a*z;let c:=1+(1-a)*z;let sh:=q*k*(1-t);let dn:=c*t+sh;let al:=0.75001-0.5*w+o*(0.24999-0.5*w);let bk:=(a-1)*(1-s*c)+δ*(0.305+0.71*T)-δ*m*G*T+r*(1+m*z);let fe:=s*(r*(2*c+T+2*k*x)+a*x*(G*(2*(c*t)+δ*(k+T)*x)+(2*c+(k+T)*x)*w));(1-δ)*G*(dn*a*(1-p)*al+a*p*sh*(1-w)+p*k*r)≤dn*((1-δ)*G*(bk+a*(s*x*(2*c-x)+m*z*w))-fe))→∀r:ℕ,17≤ r→ r < 24→let δ:ℝ:=1/r;let P:=fun b:ℕ=>0 < b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0 < v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;(b:ℝ)≤ m→E+1.53*T≤1.026→E+2.53*δ≤1.026→let u:=if b≤1 then 0 else if b=2 then 0.8 else if b=3 then 1.08+0.22*E+0.865*T else 1.27+0.454*E+0.89*T;m-b≤δ*(u*E+(2+1.04*δ+T)*T);(∀b < 3,P b)→P 3

theorem main : H1 → H2 → OMA.R_Erdos617_erdos_617_R5_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos617_erdos_617_R5_H4_R1_H2_R1_H2_R1_H2_R1
