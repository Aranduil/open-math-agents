import OMAReductions.R_Erdos617_erdos_617_R5_H4_R1_H2_R1

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace OMA.R_Erdos617_erdos_617_R5_H4_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀(r:ℕ)(z k T Q H m E J P F:ℝ),17≤r→ r<24→ r≠19→ let δ:ℝ:=1/r;0.06≤z→ 1.12*z≤k→ k≤4.001*z→ 0≤T→ 4≤ m→ m≤4+1.98*δ→ H+m*z=Q→ 0≤H→ Q≤δ*((m+T)^2-m)→ Q+1.53*T≤1.026→ Q+2.53*δ≤1.026→ δ*((1.27+0.454*Q+0.89*T)*Q+(2+1.04*δ+T)*T)< m-4→ 0≤E→ E≤T→ 0≤J→ 0≤P→ F≤δ^2/2→ let c:=1+z-k;let e:=δ*z*(1.27+1.816*z+(if 0.1≤z∧T≤0.24 then 2.89 else 0.89)*T);let γ:=δ*(2+1.04*δ+T+6.85*z);let ν:=δ*(2.2+3*z);let α:=0.43+1.9*z-0.76*T+5*δ;let L:=δ*(z*(if 0.05≤δ∧0.15≤z∧T≤0.24 then max α (0.628+0.62*z-0.615*T+5.9*δ) else α)+(0.182+2.68*z+0.32*T)*(Q-4*z));let B:=γ*E+ν*J;0≤c→ 0.24999*k+P+B≤z-L→ ∃(τ Λ Δ A D S M q l p y:ℝ),0≤τ∧δ*(m+T)≤Λ∧δ*((m+T)^2-m)≤Δ∧0≤A∧0≤D∧0≤S∧0≤M∧0≤q∧0≤l∧0≤p∧0≤y∧∀u h f r₀:ℝ,0≤f→ f≤c→ 0≤u→ 0≤h→ f*(c+2*e-2*z-f-h)≤J→ let w:=γ*u+ν*h+ν*max 0 (f-z);r₀≤1-w→ r₀≤0.75001-w/2→ (∀κ d:ℝ,0<κ→ κ≤d→ c≤d→ 1-δ+F≤d→ (f+κ*(1-f/d))*(r₀-P/κ)≤κ*(1-f/d)*(1-w)+B)→ ∃x v s t:ℝ,0≤x∧x≤1∧0≤v∧v≤1∧let bn:=A+q*max 0 (c-z+e-f-h)+D*f*max 0 (c+2*e-2*z-f-h);let K₀:=A*4+q*c+D*J;s^2≤bn∧t^2≤bn∧k*(r₀-(S*(x*(2*((1-δ)*c-f+s-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*u)+2*τ*x*(z+δ-Λ+h-Λ*u))+M*(v*(2*(1-δ-f+t-E)-k*v-(2*(c+k-(1-δ))+T)*u))+l*u+p*h+y*w))+S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+K₀+τ^2*(Δ-Q)-2*τ*((z+δ-Λ)*c+J-Λ*E))+M*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+K₀)+l*(T-E)+p*(H-J)+y*(2*(z-L-0.24999*k-P-B))≤L+k-z+P+B

def H2 : Prop :=
  ∀(r:ℕ)(z k T Q H m E J P F:ℝ),17≤r→ r<24→ r=19→ let δ:ℝ:=1/r;0.06≤z→ 1.12*z≤k→ k≤4.001*z→ 0≤T→ 4≤ m→ m≤4+1.98*δ→ H+m*z=Q→ 0≤H→ Q≤δ*((m+T)^2-m)→ Q+1.53*T≤1.026→ Q+2.53*δ≤1.026→ δ*((1.27+0.454*Q+0.89*T)*Q+(2+1.04*δ+T)*T)< m-4→ 0≤E→ E≤T→ 0≤J→ 0≤P→ F≤δ^2/2→ let c:=1+z-k;let e:=δ*z*(1.27+1.816*z+(if 0.1≤z∧T≤0.24 then 2.89 else 0.89)*T);let γ:=δ*(2+1.04*δ+T+6.85*z);let ν:=δ*(2.2+3*z);let α:=0.43+1.9*z-0.76*T+5*δ;let L:=δ*(z*(if 0.05≤δ∧0.15≤z∧T≤0.24 then max α (0.628+0.62*z-0.615*T+5.9*δ) else α)+(0.182+2.68*z+0.32*T)*(Q-4*z));let B:=γ*E+ν*J;0≤c→ 0.24999*k+P+B≤z-L→ ∃(τ Λ Δ A D S M q l p y:ℝ),0≤τ∧δ*(m+T)≤Λ∧δ*((m+T)^2-m)≤Δ∧0≤A∧0≤D∧0≤S∧0≤M∧0≤q∧0≤l∧0≤p∧0≤y∧∀u h f r₀:ℝ,0≤f→ f≤c→ 0≤u→ 0≤h→ f*(c+2*e-2*z-f-h)≤J→ let w:=γ*u+ν*h+ν*max 0 (f-z);r₀≤1-w→ r₀≤0.75001-w/2→ (∀κ d:ℝ,0<κ→ κ≤d→ c≤d→ 1-δ+F≤d→ (f+κ*(1-f/d))*(r₀-P/κ)≤κ*(1-f/d)*(1-w)+B)→ ∃x v s t:ℝ,0≤x∧x≤1∧0≤v∧v≤1∧let bn:=A+q*max 0 (c-z+e-f-h)+D*f*max 0 (c+2*e-2*z-f-h);let K₀:=A*4+q*c+D*J;s^2≤bn∧t^2≤bn∧k*(r₀-(S*(x*(2*((1-δ)*c-f+s-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*u)+2*τ*x*(z+δ-Λ+h-Λ*u))+M*(v*(2*(1-δ-f+t-E)-k*v-(2*(c+k-(1-δ))+T)*u))+l*u+p*h+y*w))+S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+K₀+τ^2*(Δ-Q)-2*τ*((z+δ-Λ)*c+J-Λ*E))+M*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+K₀)+l*(T-E)+p*(H-J)+y*(2*(z-L-0.24999*k-P-B))≤L+k-z+P+B

theorem main : H1 → H2 → OMA.R_Erdos617_erdos_617_R5_H4_R1_H2_R1.H1 := by
  intro h1 h2 r z k T Q H m E J P F hr ur
  by_cases h19 : r = 19
  · exact h2 r z k T Q H m E J P F hr ur h19
  exact h1 r z k T Q H m E J P F hr ur h19

end OMA.R_Erdos617_erdos_617_R5_H4_R1_H2_R1_H1_R1
