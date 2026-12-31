import OMAReductions.R_Erdos617_erdos_617_R5_H4_R1_H2_R1

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace OMA.R_Erdos617_erdos_617_R5_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀r:ℕ,17≤r→ r<24→ let δ:ℝ:=1/r;∀b:ℕ,b≤2→ 0<b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0<v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;(b:ℝ)≤ m→ E+1.53*T≤1.026→ E+2.53*δ≤1.026→ let u:=if b≤1 then 0 else if b=2 then 0.8 else if b=3 then 1.08+0.22*E+0.865*T else 1.27+0.454*E+0.89*T;m-b≤δ*(u*E+(2+1.04*δ+T)*T)

def H2 : Prop :=
  ∀r:ℕ,17≤r→ r<24→ let δ:ℝ:=1/r;let P:=fun b:ℕ=>0<b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0<v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;(b:ℝ)≤ m→ E+1.53*T≤1.026→ E+2.53*δ≤1.026→ let u:=if b≤1 then 0 else if b=2 then 0.8 else if b=3 then 1.08+0.22*E+0.865*T else 1.27+0.454*E+0.89*T;m-b≤δ*(u*E+(2+1.04*δ+T)*T);(∀b<3,P b)→ P 3

def H3 : Prop :=
  (∀(r:ℕ)(z k T Q H m E J P F:ℝ),17≤r→ r<24→ let δ:ℝ:=1/r;0.06≤z→ 1.12*z≤k→ k≤4.001*z→ 0≤T→ 4≤ m→ m≤4+1.98*δ→ H+m*z=Q→ 0≤H→ Q≤δ*((m+T)^2-m)→ Q+1.53*T≤1.026→ Q+2.53*δ≤1.026→ δ*((1.27+0.454*Q+0.89*T)*Q+(2+1.04*δ+T)*T)< m-4→ 0≤E→ E≤T→ 0≤J→ 0≤P→ F≤δ^2/2→ let c:=1+z-k;let e:=δ*z*(1.27+1.816*z+(if 0.1≤z∧T≤0.24 then 2.89 else 0.89)*T);let γ:=δ*(2+1.04*δ+T+6.85*z);let ν:=δ*(2.2+3*z);let α:=0.43+1.9*z-0.76*T+5*δ;let L:=δ*(z*(if 0.05≤δ∧0.15≤z∧T≤0.24 then max α (0.628+0.62*z-0.615*T+5.9*δ) else α)+(0.182+2.68*z+0.32*T)*(Q-4*z));let B:=γ*E+ν*J;0≤c→ 0.24999*k+P+B≤z-L→ ∃(τ Λ Δ A D S M q l p y:ℝ),0≤τ∧δ*(m+T)≤Λ∧δ*((m+T)^2-m)≤Δ∧0≤A∧0≤D∧0≤S∧0≤M∧0≤q∧0≤l∧0≤p∧0≤y∧∀u h f r₀:ℝ,0≤f→ f≤c→ 0≤u→ 0≤h→ f*(c+2*e-2*z-f-h)≤J→ let w:=γ*u+ν*h+ν*max 0 (f-z);r₀≤1-w→ r₀≤0.75001-w/2→ (∀κ d:ℝ,0<κ→ κ≤d→ c≤d→ 1-δ+F≤d→ (f+κ*(1-f/d))*(r₀-P/κ)≤κ*(1-f/d)*(1-w)+B)→ ∃x v s t:ℝ,0≤x∧x≤1∧0≤v∧v≤1∧let bn:=A+q*max 0 (c-z+e-f-h)+D*f*max 0 (c+2*e-2*z-f-h);let K₀:=A*4+q*c+D*J;s^2≤bn∧t^2≤bn∧k*(r₀-(S*(x*(2*((1-δ)*c-f+s-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*u)+2*τ*x*(z+δ-Λ+h-Λ*u))+M*(v*(2*(1-δ-f+t-E)-k*v-(2*(c+k-(1-δ))+T)*u))+l*u+p*h+y*w))+S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+K₀+τ^2*(Δ-Q)-2*τ*((z+δ-Λ)*c+J-Λ*E))+M*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+K₀)+l*(T-E)+p*(H-J)+y*(2*(z-L-0.24999*k-P-B))≤L+k-z+P+B)→ ∀r:ℕ,17≤r→ r<24→ let δ:ℝ:=1/r;let P:=fun b:ℕ=>0<b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0<v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;(b:ℝ)≤ m→ E+1.53*T≤1.026→ E+2.53*δ≤1.026→ let u:=if b≤1 then 0 else if b=2 then 0.8 else if b=3 then 1.08+0.22*E+0.865*T else 1.27+0.454*E+0.89*T;m-b≤δ*(u*E+(2+1.04*δ+T)*T);(∀b<4,P b)→ P 4

def H4 : Prop :=
  ∀r:ℕ,17≤r→ r<24→ let δ:ℝ:=1/r;let P:=fun b:ℕ=>0<b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0<v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;(b:ℝ)≤ m→ E+1.53*T≤1.026→ E+2.53*δ≤1.026→ let u:=if b≤1 then 0 else if b=2 then 0.8 else if b=3 then 1.08+0.22*E+0.865*T else 1.27+0.454*E+0.89*T;m-b≤δ*(u*E+(2+1.04*δ+T)*T);(∀b<5,P b)→ ∀b,5≤b→ P b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos617_erdos_617_R5_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 hcert r hr ur δ b
  have p02 : ∀ k < 3, (fun b : ℕ => 0<b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0<v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;(b:ℝ)≤ m→ E+1.53*T≤1.026→ E+2.53*δ≤1.026→ let u:=if b≤1 then 0 else if b=2 then 0.8 else if b=3 then 1.08+0.22*E+0.865*T else 1.27+0.454*E+0.89*T;m-b≤δ*(u*E+(2+1.04*δ+T)*T)) k := fun k hk => h1 r hr ur k (by omega)
  have p3 := h2 r hr ur p02
  have p03 : ∀ k < 4, (fun b : ℕ => 0<b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0<v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;(b:ℝ)≤ m→ E+1.53*T≤1.026→ E+2.53*δ≤1.026→ let u:=if b≤1 then 0 else if b=2 then 0.8 else if b=3 then 1.08+0.22*E+0.865*T else 1.27+0.454*E+0.89*T;m-b≤δ*(u*E+(2+1.04*δ+T)*T)) k := by
    intro k hk
    by_cases hk3 : k = 3
    · subst hk3; exact p3
    exact p02 k (by omega)
  have p4 := h3 hcert r hr ur p03
  have p04 : ∀ k < 5, (fun b : ℕ => 0<b→∀{U:Type}[Fintype U](a:U→U→Prop)[DecidableRel a](Y:Finset U)(v t:U→ℝ),let q:=fun f:U→ℝ=>∑i∈Y,∑j∈Y,f i*f j*if a i j then 1 else 0;let g:=fun f:U→ℝ=>∑i∈Y,t i*f i;(∀x,a x x)→(∀x y,a x y→a y x)→(∀i∈Y,0<v i)→(∀i∈Y,1≤t i)→(∀I⊆Y,(∀x∈I,∀y∈I,x≠y→¬a x y)→I.card≤b)→(∀f,(∀i∈Y,0≤f i)→q f≤(1-δ)*(∑i∈Y,f i^2/v i)+δ*g f^2)→(∀f,(∀i∈Y,0≤f i)→(∀i∈Y,f i≤v i)→q f≤g f^2-2*(1-δ)*(g f-1))→(∀i∈Y,t i=1∨2≤t i)→(∀C⊆Y,(∀x∈C,∀y∈C,a x y)→∑i∈C,v i*max 0 (2-t i)≤1-δ)→let m:=∑i∈Y,v i;let T:=∑i∈Y,v i*(t i-1);let E:=q v-m;(b:ℝ)≤ m→ E+1.53*T≤1.026→ E+2.53*δ≤1.026→ let u:=if b≤1 then 0 else if b=2 then 0.8 else if b=3 then 1.08+0.22*E+0.865*T else 1.27+0.454*E+0.89*T;m-b≤δ*(u*E+(2+1.04*δ+T)*T)) k := by
    intro k hk
    by_cases hk4 : k = 4
    · subst hk4; exact p4
    exact p03 k (by omega)
  by_cases h5 : 5 ≤ b
  · exact h4 r hr ur p04 b h5
  exact p04 b (by omega)

end OMA.R_Erdos617_erdos_617_R5_H4_R1_H2_R1_H2_R1
