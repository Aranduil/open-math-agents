import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1

/-!
分别估计标准 Mellin 频带外的误差和辅助素数幂的能量。
改编自 OpenAI/math 的 JointDickman.Counting。
-/
open Filter Topology Finset Real
open scoped ComplexConjugate

open OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
namespace OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  (∃ M C:ℝ,0≤C∧∀ x:ℝ,2≤x→|(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) →
  (∃ C:ℝ,0<C∧∀ᶠ H:ℝ in atTop,∀ h:1≤log (lastP.choose H),∀ᶠ N:ℕ in atTop,∀ F:ℕ→ℂ,multLaw.choose F→(∀ n,‖F n‖≤1)→∀ S:Set ℝ,∀ T:ℝ,MeasurableSet S→0<T→S⊆Set.Ioc (-T) T→loss.choose C H h N F S T≤0)

def H2 : Prop :=
  (Tendsto (fun x:ℝ => log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ)))
    atTop (𝓝 (exp (-eulerMascheroniConstant)))) →
  (∃ M C:ℝ,0≤C∧∀ x:ℝ,2≤x→|(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) →
  (∀ B:ℝ,1/2≤B→∃ A δ:ℝ,0<A∧0<δ∧∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),U^(1/2:ℝ)≤|Z|→|Z|≤U^B→U≤(L:ℝ)→(R:ℝ)≤2*U→‖∑ n∈Icc L R,Complex.exp ((2*Real.pi*(a*(n:ℝ)+Z*log (n:ℝ)):ℝ)*Complex.I)‖≤A*U^(1-δ)) →
  (∀ P Q H:ℝ,2*exp 1≤P→P≤Q→1≤log P→∀ h:1≤log Q,2≤res.choose P Q→2≤H→∀ a b:ℝ,0<a→a≤b→b<1/12→∃ D:ℝ,0<D∧∀ e:ℝ,0<e→∀ᶠ N:ℕ in atTop,∀ F:ℕ→ℂ,multLaw.choose F→(∀ n,‖F n‖≤1)→∀ E:Set ℝ,∀ T c:ℝ,MeasurableSet E→0<T→T≤N→E⊆Set.Ioc (-T) T→E⊆band.choose P Q h N F→(∀ k∈bins.choose H a b N,∀ t∈E,‖cof.choose H a b N F k t‖≤c)→powerLoss.choose H a b N F E D c≤e)

theorem main : H1 → H2 → OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro a b m r t
  exact ⟨a r,b m r t⟩

end OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
