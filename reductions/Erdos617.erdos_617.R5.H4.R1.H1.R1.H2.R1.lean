import OMAReductions.R_Erdos617_erdos_617_R5_H4_R1_H1_R1

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace OMA.R_Erdos617_erdos_617_R5_H4_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀δ:ℝ,0.02941≤δ→δ≤0.04167→∀b:ℕ,b≤2→0<b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0<v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;q v-2*m+b+1.53*T≤1.012→ E+1.53*T≤1.012→ m-b≤2.08*δ∧m-b≤δ*(E*(1.06+(0.545+5.29*δ)*E)+T*(2+1.04*δ+(1.606-0.38*δ)*E+T))

def H2 : Prop :=
  ∀δ:ℝ,0.02941≤δ→δ≤0.04167→let P:=fun b:ℕ=>0<b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0<v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;q v-2*m+b+1.53*T≤1.012→ E+1.53*T≤1.012→ m-b≤2.08*δ∧m-b≤δ*(E*(1.06+(0.545+5.29*δ)*E)+T*(2+1.04*δ+(1.606-0.38*δ)*E+T));(∀b<3,P b)→P 3

def H3 : Prop :=
  ∀δ:ℝ,0.02941≤δ→δ≤0.04167→let P:=fun b:ℕ=>0<b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0<v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;q v-2*m+b+1.53*T≤1.012→ E+1.53*T≤1.012→ m-b≤2.08*δ∧m-b≤δ*(E*(1.06+(0.545+5.29*δ)*E)+T*(2+1.04*δ+(1.606-0.38*δ)*E+T));(∀b<6,P b)→∀b,6≤b→P b

def H4 : Prop :=
  (∀(b:ℕ)(δ z k T Q H m E J P F:ℝ),4≤b→ b≤5→ 0.02941≤δ→ δ≤0.04167→ 0.098≤z→ 1.85*z≤k→ k≤4.001*z→ 0≤T→ T≤0.67→ (b:ℝ)≤ m→ m≤b+0.09→ H+m*z=Q→ 0≤H→ Q≤δ*((m+T)^2-m)→ Q≤1.012-1.53*T→ δ*(Q*(1.06+(0.545+5.29*δ)*Q)+T*(2+1.04*δ+(1.606-0.38*δ)*Q+T))< m-b→ 0≤E→ E≤T→ 0≤J→ 0≤P→ F≤δ→ let c:=1+z-k;let e:=δ*z*(1.04+1.85*z);let γ:=δ*(2.05+T+1.9*Q);let ν:=2.08*δ+(2.5-1.8*T)*z*z;let L:=0.31*δ*z*Q;let B:=γ*E+ν*J;0≤c→ 0.24999*k+P+B≤z→ ∃(sw:Bool),(sw=true→ b=5)∧((sw=true→ 0.24999*k+P+B≤z-L)→ ∃(τ Λ Δ A S M q l p y:ℝ),0≤τ∧δ*(m+T)≤Λ∧δ*((m+T)^2-m)≤Δ∧0≤A∧0≤S∧0≤M∧0≤q∧0≤l∧0≤p∧0≤y∧∀u h f r:ℝ,0≤f→ f≤c→ 0≤u→ 0≤h→ f*(c+2*e-2*z-f-h)≤J→ r≤1-(γ*u+ν*h)→ r≤0.75001-(γ*u+ν*h)/2→ (∀κ d:ℝ,0<κ→ κ≤d→ c≤d→ 1-δ+F≤d→ (f+κ*(1-f/d))*(r-P/κ)≤κ*(1-f/d)*(1-(γ*u+ν*h))+B)→ ∃x w s t:ℝ,0≤x∧x≤1∧0≤w∧w≤1∧s^2≤q*max 0 (c-z+e-f-h)+A∧t^2≤q*max 0 (c-z+e-f-h)+A∧k*(r-(S*(x*(2*((1-δ)*c-f+s-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*u)+2*τ*x*(z+δ-Λ+h-Λ*u))+M*(w*(2*(1-δ-f+t-E)-(if sw then k*w else k)-(2*(c+k-(1-δ))+T)*u))+l*u+p*h+y*(γ*u+ν*h)))+S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+q*c+A*(if sw then 5 else m)+τ^2*(Δ-Q)-2*τ*((z+δ-Λ)*c+J-Λ*E))+M*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+q*c+A*(if sw then 5 else m))+l*(T-E)+p*(H-J)+y*(2*(z-(if sw then L else 0)-0.24999*k-P-B))≤L+k-z+P+B))→∀δ:ℝ,0.02941≤δ→δ≤0.04167→let P:=fun b:ℕ=>0<b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0<v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;q v-2*m+b+1.53*T≤1.012→ E+1.53*T≤1.012→ m-b≤2.08*δ∧m-b≤δ*(E*(1.06+(0.545+5.29*δ)*E)+T*(2+1.04*δ+(1.606-0.38*δ)*E+T));(∀b<4,P b)→P 4∧P 5

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos617_erdos_617_R5_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 hcert δ ld ud b
  have p02 : ∀ k < 3, (fun b : ℕ => 0<b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0<v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;q v-2*m+b+1.53*T≤1.012→ E+1.53*T≤1.012→ m-b≤2.08*δ∧m-b≤δ*(E*(1.06+(0.545+5.29*δ)*E)+T*(2+1.04*δ+(1.606-0.38*δ)*E+T))) k := fun k hk => h1 δ ld ud k (by omega)
  have p3 := h2 δ ld ud p02
  have p03 : ∀ k < 4, (fun b : ℕ => 0<b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0<v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;q v-2*m+b+1.53*T≤1.012→ E+1.53*T≤1.012→ m-b≤2.08*δ∧m-b≤δ*(E*(1.06+(0.545+5.29*δ)*E)+T*(2+1.04*δ+(1.606-0.38*δ)*E+T))) k := by
    intro k hk
    by_cases hk3 : k = 3
    · subst hk3; exact p3
    exact p02 k (by omega)
  have p45 := h4 hcert δ ld ud p03
  have p05 : ∀ k < 6, (fun b : ℕ => 0<b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0<v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;q v-2*m+b+1.53*T≤1.012→ E+1.53*T≤1.012→ m-b≤2.08*δ∧m-b≤δ*(E*(1.06+(0.545+5.29*δ)*E)+T*(2+1.04*δ+(1.606-0.38*δ)*E+T))) k := by
    intro k hk
    by_cases hk4 : k = 4
    · subst hk4; exact p45.1
    by_cases hk5 : k = 5
    · subst hk5; exact p45.2
    exact p03 k (by omega)
  by_cases h6 : 6 ≤ b
  · exact h3 δ ld ud p05 b h6
  exact p05 b (by omega)

end OMA.R_Erdos617_erdos_617_R5_H4_R1_H1_R1_H2_R1
