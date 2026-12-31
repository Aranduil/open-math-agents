import OMAReductions.R_Erdos617_erdos_617_R5_H4_R1_H1_R1

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace OMA.R_Erdos617_erdos_617_R5_H4_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀(b:ℕ)(δ z k T Q H m E J P F:ℝ),4≤b→ b≤5→ b=4→ 0.02941≤δ→ δ≤0.04167→ 0.098≤z→ 1.85*z≤k→ k≤4.001*z→ 0≤T→ T≤0.67→ (b:ℝ)≤ m→ m≤b+0.09→ H+m*z=Q→ 0≤H→ Q≤δ*((m+T)^2-m)→ Q≤1.012-1.53*T→ δ*(Q*(1.06+(0.545+5.29*δ)*Q)+T*(2+1.04*δ+(1.606-0.38*δ)*Q+T))< m-b→ 0≤E→ E≤T→ 0≤J→ 0≤P→ F≤δ→ let c:=1+z-k;let e:=δ*z*(1.04+1.85*z);let γ:=δ*(2.05+T+1.9*Q);let ν:=2.08*δ+(2.5-1.8*T)*z*z;let L:=0.31*δ*z*Q;let B:=γ*E+ν*J;0≤c→ 0.24999*k+P+B≤z→ ∃(sw:Bool),(sw=true→ b=5)∧((sw=true→ 0.24999*k+P+B≤z-L)→ ∃(τ Λ Δ A S M q l p y:ℝ),0≤τ∧δ*(m+T)≤Λ∧δ*((m+T)^2-m)≤Δ∧0≤A∧0≤S∧0≤M∧0≤q∧0≤l∧0≤p∧0≤y∧∀u h f r:ℝ,0≤f→ f≤c→ 0≤u→ 0≤h→ f*(c+2*e-2*z-f-h)≤J→ r≤1-(γ*u+ν*h)→ r≤0.75001-(γ*u+ν*h)/2→ (∀κ d:ℝ,0<κ→ κ≤d→ c≤d→ 1-δ+F≤d→ (f+κ*(1-f/d))*(r-P/κ)≤κ*(1-f/d)*(1-(γ*u+ν*h))+B)→ ∃x w s t:ℝ,0≤x∧x≤1∧0≤w∧w≤1∧s^2≤q*max 0 (c-z+e-f-h)+A∧t^2≤q*max 0 (c-z+e-f-h)+A∧k*(r-(S*(x*(2*((1-δ)*c-f+s-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*u)+2*τ*x*(z+δ-Λ+h-Λ*u))+M*(w*(2*(1-δ-f+t-E)-(if sw then k*w else k)-(2*(c+k-(1-δ))+T)*u))+l*u+p*h+y*(γ*u+ν*h)))+S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+q*c+A*(if sw then 5 else m)+τ^2*(Δ-Q)-2*τ*((z+δ-Λ)*c+J-Λ*E))+M*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+q*c+A*(if sw then 5 else m))+l*(T-E)+p*(H-J)+y*(2*(z-(if sw then L else 0)-0.24999*k-P-B))≤L+k-z+P+B)

def H2 : Prop :=
  ∀(b:ℕ)(δ z k T Q H m E J P F:ℝ),4≤b→ b≤5→ b=5→ (k≤2.42*z∨3*z≤k)→ 0.02941≤δ→ δ≤0.04167→ 0.098≤z→ 1.85*z≤k→ k≤4.001*z→ 0≤T→ T≤0.67→ (b:ℝ)≤ m→ m≤b+0.09→ H+m*z=Q→ 0≤H→ Q≤δ*((m+T)^2-m)→ Q≤1.012-1.53*T→ δ*(Q*(1.06+(0.545+5.29*δ)*Q)+T*(2+1.04*δ+(1.606-0.38*δ)*Q+T))< m-b→ 0≤E→ E≤T→ 0≤J→ 0≤P→ F≤δ→ let c:=1+z-k;let e:=δ*z*(1.04+1.85*z);let γ:=δ*(2.05+T+1.9*Q);let ν:=2.08*δ+(2.5-1.8*T)*z*z;let L:=0.31*δ*z*Q;let B:=γ*E+ν*J;0≤c→ 0.24999*k+P+B≤z→ ∃(sw:Bool),(sw=true→ b=5)∧((sw=true→ 0.24999*k+P+B≤z-L)→ ∃(τ Λ Δ A S M q l p y:ℝ),0≤τ∧δ*(m+T)≤Λ∧δ*((m+T)^2-m)≤Δ∧0≤A∧0≤S∧0≤M∧0≤q∧0≤l∧0≤p∧0≤y∧∀u h f r:ℝ,0≤f→ f≤c→ 0≤u→ 0≤h→ f*(c+2*e-2*z-f-h)≤J→ r≤1-(γ*u+ν*h)→ r≤0.75001-(γ*u+ν*h)/2→ (∀κ d:ℝ,0<κ→ κ≤d→ c≤d→ 1-δ+F≤d→ (f+κ*(1-f/d))*(r-P/κ)≤κ*(1-f/d)*(1-(γ*u+ν*h))+B)→ ∃x w s t:ℝ,0≤x∧x≤1∧0≤w∧w≤1∧s^2≤q*max 0 (c-z+e-f-h)+A∧t^2≤q*max 0 (c-z+e-f-h)+A∧k*(r-(S*(x*(2*((1-δ)*c-f+s-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*u)+2*τ*x*(z+δ-Λ+h-Λ*u))+M*(w*(2*(1-δ-f+t-E)-(if sw then k*w else k)-(2*(c+k-(1-δ))+T)*u))+l*u+p*h+y*(γ*u+ν*h)))+S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+q*c+A*(if sw then 5 else m)+τ^2*(Δ-Q)-2*τ*((z+δ-Λ)*c+J-Λ*E))+M*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+q*c+A*(if sw then 5 else m))+l*(T-E)+p*(H-J)+y*(2*(z-(if sw then L else 0)-0.24999*k-P-B))≤L+k-z+P+B)

def H3 : Prop :=
  ∀(b:ℕ)(δ z k T Q H m E J P F:ℝ),4≤b→ b≤5→ b=5→ 2.42*z≤k→ k≤3*z→ z≤0.128→ 0.02941≤δ→ δ≤0.04167→ 0.098≤z→ 1.85*z≤k→ k≤4.001*z→ 0≤T→ T≤0.67→ (b:ℝ)≤ m→ m≤b+0.09→ H+m*z=Q→ 0≤H→ Q≤δ*((m+T)^2-m)→ Q≤1.012-1.53*T→ δ*(Q*(1.06+(0.545+5.29*δ)*Q)+T*(2+1.04*δ+(1.606-0.38*δ)*Q+T))< m-b→ 0≤E→ E≤T→ 0≤J→ 0≤P→ F≤δ→ let c:=1+z-k;let e:=δ*z*(1.04+1.85*z);let γ:=δ*(2.05+T+1.9*Q);let ν:=2.08*δ+(2.5-1.8*T)*z*z;let L:=0.31*δ*z*Q;let B:=γ*E+ν*J;0≤c→ 0.24999*k+P+B≤z→ ∃(sw:Bool),(sw=true→ b=5)∧((sw=true→ 0.24999*k+P+B≤z-L)→ ∃(τ Λ Δ A S M q l p y:ℝ),0≤τ∧δ*(m+T)≤Λ∧δ*((m+T)^2-m)≤Δ∧0≤A∧0≤S∧0≤M∧0≤q∧0≤l∧0≤p∧0≤y∧∀u h f r:ℝ,0≤f→ f≤c→ 0≤u→ 0≤h→ f*(c+2*e-2*z-f-h)≤J→ r≤1-(γ*u+ν*h)→ r≤0.75001-(γ*u+ν*h)/2→ (∀κ d:ℝ,0<κ→ κ≤d→ c≤d→ 1-δ+F≤d→ (f+κ*(1-f/d))*(r-P/κ)≤κ*(1-f/d)*(1-(γ*u+ν*h))+B)→ ∃x w s t:ℝ,0≤x∧x≤1∧0≤w∧w≤1∧s^2≤q*max 0 (c-z+e-f-h)+A∧t^2≤q*max 0 (c-z+e-f-h)+A∧k*(r-(S*(x*(2*((1-δ)*c-f+s-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*u)+2*τ*x*(z+δ-Λ+h-Λ*u))+M*(w*(2*(1-δ-f+t-E)-(if sw then k*w else k)-(2*(c+k-(1-δ))+T)*u))+l*u+p*h+y*(γ*u+ν*h)))+S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+q*c+A*(if sw then 5 else m)+τ^2*(Δ-Q)-2*τ*((z+δ-Λ)*c+J-Λ*E))+M*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+q*c+A*(if sw then 5 else m))+l*(T-E)+p*(H-J)+y*(2*(z-(if sw then L else 0)-0.24999*k-P-B))≤L+k-z+P+B)

def H4 : Prop :=
  ∀(b:ℕ)(δ z k T Q H m E J P F:ℝ),4≤b→ b≤5→ b=5→ 2.42*z≤k→ k≤3*z→ 0.128≤z→ 0.02941≤δ→ δ≤0.04167→ 0.098≤z→ 1.85*z≤k→ k≤4.001*z→ 0≤T→ T≤0.67→ (b:ℝ)≤ m→ m≤b+0.09→ H+m*z=Q→ 0≤H→ Q≤δ*((m+T)^2-m)→ Q≤1.012-1.53*T→ δ*(Q*(1.06+(0.545+5.29*δ)*Q)+T*(2+1.04*δ+(1.606-0.38*δ)*Q+T))< m-b→ 0≤E→ E≤T→ 0≤J→ 0≤P→ F≤δ→ let c:=1+z-k;let e:=δ*z*(1.04+1.85*z);let γ:=δ*(2.05+T+1.9*Q);let ν:=2.08*δ+(2.5-1.8*T)*z*z;let L:=0.31*δ*z*Q;let B:=γ*E+ν*J;0≤c→ 0.24999*k+P+B≤z→ ∃(sw:Bool),(sw=true→ b=5)∧((sw=true→ 0.24999*k+P+B≤z-L)→ ∃(τ Λ Δ A S M q l p y:ℝ),0≤τ∧δ*(m+T)≤Λ∧δ*((m+T)^2-m)≤Δ∧0≤A∧0≤S∧0≤M∧0≤q∧0≤l∧0≤p∧0≤y∧∀u h f r:ℝ,0≤f→ f≤c→ 0≤u→ 0≤h→ f*(c+2*e-2*z-f-h)≤J→ r≤1-(γ*u+ν*h)→ r≤0.75001-(γ*u+ν*h)/2→ (∀κ d:ℝ,0<κ→ κ≤d→ c≤d→ 1-δ+F≤d→ (f+κ*(1-f/d))*(r-P/κ)≤κ*(1-f/d)*(1-(γ*u+ν*h))+B)→ ∃x w s t:ℝ,0≤x∧x≤1∧0≤w∧w≤1∧s^2≤q*max 0 (c-z+e-f-h)+A∧t^2≤q*max 0 (c-z+e-f-h)+A∧k*(r-(S*(x*(2*((1-δ)*c-f+s-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*u)+2*τ*x*(z+δ-Λ+h-Λ*u))+M*(w*(2*(1-δ-f+t-E)-(if sw then k*w else k)-(2*(c+k-(1-δ))+T)*u))+l*u+p*h+y*(γ*u+ν*h)))+S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+q*c+A*(if sw then 5 else m)+τ^2*(Δ-Q)-2*τ*((z+δ-Λ)*c+J-Λ*E))+M*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+q*c+A*(if sw then 5 else m))+l*(T-E)+p*(H-J)+y*(2*(z-(if sw then L else 0)-0.24999*k-P-B))≤L+k-z+P+B)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos617_erdos_617_R5_H4_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 b δ z k T Q H m E J P F hb4 hb5
  by_cases c4 : b = 4
  · exact h1 b δ z k T Q H m E J P F hb4 hb5 c4
  have c5 : b = 5 := by omega
  rcases le_total k (2.42 * z) with hk1 | hk1
  · exact h2 b δ z k T Q H m E J P F hb4 hb5 c5 (Or.inl hk1)
  rcases le_total (3 * z) k with hk2 | hk2
  · exact h2 b δ z k T Q H m E J P F hb4 hb5 c5 (Or.inr hk2)
  rcases le_total z 0.128 with hz | hz
  · exact h3 b δ z k T Q H m E J P F hb4 hb5 c5 hk1 hk2 hz
  exact h4 b δ z k T Q H m E J P F hb4 hb5 c5 hk1 hk2 hz

end OMA.R_Erdos617_erdos_617_R5_H4_R1_H1_R1_H1_R1
