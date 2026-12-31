import OMAReductions.R_Erdos617_erdos_617_R5_H3_R1_H3_R1

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace OMA.R_Erdos617_erdos_617_R5_H3_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀δ:ℝ,0.01428≤δ→46*δ≤1→∀a z T:ℝ,1.35≤a→a≤4.001→0.05≤z→z≤0.144→0≤T→T≤0.62→(a≤1.5∨z≤0.0805)→let k:=z*a;let c:=1+z-k;let g:=δ*(2+T+2.8*z);let v:=2.12*δ+1.18*z*z;let R:=1.044-1.625*T;let H:=R-z*(7.44-6.39*T-2.7*T*T-6.5*T*T*T);∃(s b m M Y w q:ℝ),0≤ s∧0≤ b∧0≤ m∧0≤M∧0≤Y∧0≤w∧0≤q∧∀f:ℝ,0≤f→ f≤1→∃(j p o t x y i:ℝ),0≤ j∧0≤p∧p≤t∧0 < t∧t≤1∧0≤ o∧o≤1∧0≤x∧x≤1∧0≤y∧y≤1∧0≤ i∧let u:=1+2*Y+j;let e:=t*k*(1-f);let W:=u*f+e;let A:=M+(s+b/2)*w^2*z;let C:=2*s*x+b*y;let K:=(1-p)*(0.5+0.5*o)*W+p*e;let Q:=(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-0.24999*k)-(s+b/2)*((2*w*z*q+q^2*(1-k))*c+w^2*z*R)-m*g*T-M*H+k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2-f)+C*(w*z+q*(1-k-f)))+i*f*(1-k-z-f);let D:=(u+m)*g-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y);let B:=k*((1-p)*(0.75001+0.24999*o)*W+p*e);0≤W*Q-B∧0≤W*(Q+D*T)-(B+p*u*k*g*T)∧0≤W*((m+Y)*g-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2))+K*g∧0≤W*(k*(A+v*Y-C*q)-i*f)+K*v*k∧0≤W*(A+v*u-i)-p*u*k*v

def H2 : Prop :=
  ∀δ:ℝ,0.01428≤δ→46*δ≤1→∀a z T:ℝ,1.35≤a→a≤4.001→0.05≤z→z≤0.144→0≤T→T≤0.62→(a≤2.1∨z≤0.078∨(z≤0.11∧(a≤3.0505∨0.31≤T)))→let k:=z*a;let c:=1+z-k;let g:=δ*(1.78+12*z+0.81*T);let v:=2.12*δ+1.18*z*z;let R:=1.044-1.625*T;let H:=R-z*(7.44-6.39*T-2.7*T*T-6.5*T*T*T);∃(s b m M Y w q:ℝ),0≤ s∧0≤ b∧0≤ m∧0≤M∧0≤Y∧0≤w∧0≤q∧∀f:ℝ,0≤f→ f≤1→∃(j p o t x y i:ℝ),0≤ j∧0≤p∧p≤t∧0 < t∧t≤1∧0≤ o∧o≤1∧0≤x∧x≤1∧0≤y∧y≤1∧0≤ i∧let u:=1+2*Y+j;let e:=t*k*(1-f);let W:=u*f+e;let A:=M+(s+b/2)*w^2*z;let C:=2*s*x+b*y;let K:=(1-p)*(0.5+0.5*o)*W+p*e;let Q:=(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-0.24999*k)-(s+b/2)*((2*w*z*q+q^2*(1-k))*c+w^2*z*R)-m*g*T-M*H+k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2-f)+C*(w*z+q*(1-k-f)))+i*f*(1-k-z-f);let D:=(u+m)*g-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y);let B:=k*((1-p)*(0.75001+0.24999*o)*W+p*e);0≤W*Q-B∧0≤W*(Q+D*T)-(B+p*u*k*g*T)∧0≤W*((m+Y)*g-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2))+K*g∧0≤W*(k*(A+v*Y-C*q)-i*f)+K*v*k∧0≤W*(A+v*u-i)-p*u*k*v

def H3 : Prop :=
  ∀δ:ℝ,0.01428≤δ→46*δ≤1→∀a z T:ℝ,3.0505≤a→a≤4.001→0.078≤z→z≤0.11→0≤T→T≤0.31→let k:=z*a;let c:=1+z-k;let g:=δ*(1.78+12*z+0.81*T);let v:=2.12*δ+1.18*z*z;let R:=1.044-1.625*T;let H:=R-z*(7.44-6.39*T-2.7*T*T-6.5*T*T*T);∃(s b m M Y w q:ℝ),0≤ s∧0≤ b∧0≤ m∧0≤M∧0≤Y∧0≤w∧0≤q∧∀f:ℝ,0≤f→ f≤1→∃(j p o t x y i:ℝ),0≤ j∧0≤p∧p≤t∧0 < t∧t≤1∧0≤ o∧o≤1∧0≤x∧x≤1∧0≤y∧y≤1∧0≤ i∧let u:=1+2*Y+j;let e:=t*k*(1-f);let W:=u*f+e;let A:=M+(s+b/2)*w^2*z;let C:=2*s*x+b*y;let K:=(1-p)*(0.5+0.5*o)*W+p*e;let Q:=(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-0.24999*k)-(s+b/2)*((2*w*z*q+q^2*(1-k))*c+w^2*z*R)-m*g*T-M*H+k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2-f)+C*(w*z+q*(1-k-f)))+i*f*(1-k-z-f);let D:=(u+m)*g-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y);let B:=k*((1-p)*(0.75001+0.24999*o)*W+p*e);0≤W*Q-B∧0≤W*(Q+D*T)-(B+p*u*k*g*T)∧0≤W*((m+Y)*g-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2))+K*g∧0≤W*(k*(A+v*Y-C*q)-i*f)+K*v*k∧0≤W*(A+v*u-i)-p*u*k*v

def H4 : Prop :=
  ∀δ:ℝ,0.01428≤δ→46*δ≤1→∀a z T:ℝ,2.1≤a→a≤4.001→0.11≤z→z≤0.144→0≤T→T≤0.62→let k:=z*a;let c:=1+z-k;let g:=δ*(1.78+12*z+0.81*T);let v:=2.12*δ+1.18*z*z;let R:=1.044-1.625*T;let H:=R-z*(7.44-6.39*T-2.7*T*T-6.5*T*T*T);∃(s b m M Y w q:ℝ),0≤ s∧0≤ b∧0≤ m∧0≤M∧0≤Y∧0≤w∧0≤q∧∀f:ℝ,0≤f→ f≤1→∃(j p o t x y i:ℝ),0≤ j∧0≤p∧p≤t∧0 < t∧t≤1∧0≤ o∧o≤1∧0≤x∧x≤1∧0≤y∧y≤1∧0≤ i∧let u:=1+2*Y+j;let e:=t*k*(1-f);let W:=u*f+e;let A:=M+(s+b/2)*w^2*z;let C:=2*s*x+b*y;let K:=(1-p)*(0.5+0.5*o)*W+p*e;let Q:=(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-0.24999*k)-(s+b/2)*((2*w*z*q+q^2*(1-k))*c+w^2*z*R)-m*g*T-M*H+k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2-f)+C*(w*z+q*(1-k-f)))+i*f*(1-k-z-f);let D:=(u+m)*g-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y);let B:=k*((1-p)*(0.75001+0.24999*o)*W+p*e);0≤W*Q-B∧0≤W*(Q+D*T)-(B+p*u*k*g*T)∧0≤W*((m+Y)*g-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2))+K*g∧0≤W*(k*(A+v*Y-C*q)-i*f)+K*v*k∧0≤W*(A+v*u-i)-p*u*k*v

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos617_erdos_617_R5_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 δ ld ud l a z T la ua lz uz nt ut hl
  cases l
  · dsimp only
    rcases le_total a 2.1 with ha | ha
    · exact h2 δ ld ud a z T la ua lz uz nt ut (.inl ha)
    rcases le_total z 0.078 with hz1 | hz1
    · exact h2 δ ld ud a z T la ua lz uz nt ut (.inr (.inl hz1))
    rcases le_total z 0.11 with hz2 | hz2
    · rcases le_total a 3.0505 with ha2 | ha2
      · exact h2 δ ld ud a z T la ua lz uz nt ut (.inr (.inr ⟨hz2, .inl ha2⟩))
      rcases le_total T 0.31 with hT | hT
      · exact h3 δ ld ud a z T ha2 ua hz1 hz2 nt hT
      exact h2 δ ld ud a z T la ua lz uz nt ut (.inr (.inr ⟨hz2, .inr hT⟩))
    exact h4 δ ld ud a z T ha ua hz2 uz nt ut
  · dsimp only
    exact h1 δ ld ud a z T la ua lz uz nt ut (hl rfl)

end OMA.R_Erdos617_erdos_617_R5_H3_R1_H3_R1_H1_R1
