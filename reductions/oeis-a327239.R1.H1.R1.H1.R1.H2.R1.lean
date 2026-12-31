import OMAReductions.R_oeis_a327239_R1_H1_R1_H1_R1
import Mathlib

-- Reduction oeis-a327239.R1.H1.R1.H1.R1.H2.R1 of step oeis-a327239.R1.H1.R1.H1.R1.H2
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a327239_R1_H1_R1_H1_R1_H2_R1


/-!
# Sparse dyadic decorrelation for the Kolakoski gap problem

Source: https://oeis.org/A327239. For background on fixed-lag
correlations see B. Shen, arXiv:1703.00180. We use no uniformness
hypothesis. Here the variables are the signed imbalances in two
adjacent blocks of pairs, averaged over all translates.

H1 is proved below. H2, the remaining question, allows arbitrarily
large gaps between good scales. At a good scale even a positive
cross term up to half of the energy (plus a bounded error depending
on the scale) suffices. A loss accumulates only at those scales;
at all intervening doublings normalized energy cannot grow except
for endpoint errors. All lengths are chosen before sending m to infinity.
-/
open OMA.S_oeis_a327239 Finset Filter

noncomputable section

private def block (f : ℕ → ℝ) (L i : ℕ) := ∑ j ∈ range L, f (i+j)
private def E (f : ℕ → ℝ) (L m : ℕ) := ∑ i ∈ range m, (block f L i)^2
private def C (f : ℕ → ℝ) (L m : ℕ) := ∑ i ∈ range m, block f L i * block f L (i+L)

private theorem split (f : ℕ → ℝ) (L i : ℕ) :
    block f (2*L) i = block f L i + block f L (i+L) := by
  simp only [block,two_mul,sum_range_add,add_assoc]

private theorem bound (f : ℕ → ℝ) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1) (L i : ℕ) :
    (block f L i)^2 ≤ (L:ℝ)^2 := by
  have lo : -(L:ℝ) ≤ block f L i := by
    simpa [block] using sum_le_sum (s:=range L) (fun j _ => (hf (i+j)).1)
  have hi : block f L i ≤ (L:ℝ) := by
    simpa [block] using sum_le_sum (s:=range L) (fun j _ => (hf (i+j)).2)
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]

def H1 : Prop :=
  ∀ f : ℕ → ℝ, (∀ i, -1 ≤ f i ∧ f i ≤ 1) → ∀ L m : ℕ,
    (∑ i ∈ range m, (∑ j ∈ range L, f (i+L+j))^2) ≤
      (∑ i ∈ range m, (∑ j ∈ range L, f (i+j))^2) + (L:ℝ)^3

def H2 : Prop :=
  let S := fun L i : ℕ => ∑ j ∈ range L,
    ((kolakoski (2*(i+j)):ℝ) - kolakoski (2*(i+j)+1))
  ∀ N : ℕ, ∃ n ≥ N, ∃ B : ℝ, ∀ᶠ m : ℕ in atTop,
    2 * (∑ i ∈ range m, S (2^n) i * S (2^n) (i+2^n)) ≤
      (∑ i ∈ range m, (S (2^n) i)^2) + B

theorem translatedEnergy : H1 := by
  intro f hf L m
  let g := fun i => (block f L i)^2
  have eq : (∑ i ∈ range m, g i) + (∑ i ∈ range L, g (m+i)) =
      (∑ i ∈ range L, g i) + ∑ i ∈ range m, g (i+L) := by
    rw [← sum_range_add, Nat.add_comm m L, sum_range_add]
    simp only [Nat.add_comm L]
  have pos : 0 ≤ ∑ i ∈ range L, g i :=
    sum_nonneg fun i _ => sq_nonneg _
  have last : (∑ i ∈ range L, g (m+i)) ≤ (L:ℝ)*(L:ℝ)^2 := by
    simpa [g] using sum_le_sum (s:=range L) (fun i _ => bound f hf L (m+i))
  change (∑ i ∈ range m, g (i+L)) ≤ (∑ i ∈ range m, g i) + (L:ℝ)^3
  linarith

private theorem growth (edge : H1) (f : ℕ → ℝ) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1) (L m : ℕ) :
    E f (2*L) m ≤ 4 * E f L m + 2*(L:ℝ)^3 ∧
    E f (2*L) m ≤ 2 * E f L m + 2*C f L m + (L:ℝ)^3 := by
  let g := block f L
  have last : (∑ i ∈ range m, (g (i+L))^2) ≤ E f L m + (L:ℝ)^3 := edge f hf L m
  have decomp : E f (2*L) m = E f L m + 2 * C f L m + ∑ i ∈ range m, (g (i+L))^2 := by
    simp only [E,C,split,g,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  have cross : 2 * C f L m ≤ E f L m + ∑ i ∈ range m, (g (i+L))^2 := by
    simp only [E,C,g,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    nlinarith [sq_nonneg (block f L i - block f L (i+L))]
  constructor <;> linarith


private def control (f : ℕ → ℝ) (n : ℕ) (c : ℝ) : Prop :=
  ∃ A : ℝ, ∀ᶠ m : ℕ in atTop, E f (2^n) m ≤ c * ((↑(2^n : ℕ) : ℝ)^2) * m + A

private theorem forward (edge : H1) (f : ℕ → ℝ) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1)
    {j k : ℕ} {c : ℝ} (h : control f j c) (le : j ≤ k) : control f k c := by
  induction k,le using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    obtain ⟨A,bnd⟩ := ih
    let L : ℕ := 2^k
    refine ⟨4*A + 2*(L:ℝ)^3, ?_⟩
    filter_upwards [bnd] with m hm
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    refine (growth edge f hf L m).1.trans ?_
    change E f L m ≤ c * (L:ℝ)^2 * m + A at hm
    change _ ≤ c * (2*(L:ℝ))^2 * m + _
    linarith

private theorem decrease (edge : H1) (f : ℕ → ℝ) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1)
    (good : ∀ N : ℕ, ∃ n ≥ N, ∃ B : ℝ, ∀ᶠ m : ℕ in atTop,
      2 * C f (2^n) m ≤ E f (2^n) m + B) (r : ℕ) :
    ∃ n, control f n ((3/4)^r) := by
  induction r with
  | zero =>
    refine ⟨0,0,Eventually.of_forall fun m => ?_⟩
    simpa [E] using sum_le_sum (s:=range m) (fun i _ => bound f hf 1 i)
  | succ r ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨n,hn,B,cross⟩ := good j
    obtain ⟨A,energy⟩ := forward edge f hf hj hn
    let L : ℕ := 2^n
    refine ⟨n+1,3*A+B+(L:ℝ)^3,?_⟩
    filter_upwards [energy,cross] with m hm cm
    rw [pow_succ' (2:ℕ), Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    refine (growth edge f hf L m).2.trans ?_
    change E f L m ≤ (3/4)^r * (L:ℝ)^2 * m + A at hm
    change 2*C f L m ≤ E f L m + B at cm
    change _ ≤ (3/4)^r * (3/4) * (2*(L:ℝ))^2 * m + _
    linarith

private theorem clip (f : ℕ → ℝ) (L m : ℕ) (t : ℝ) (ht : 0 < t)
    (h : E f L m ≤ (m:ℝ)*t^2) : (∑ i ∈ range m, max (block f L i) 0) ≤ m*t := by
  have hle (i : ℕ) (_ : i ∈ range m) :
      2*t*max (block f L i) 0 ≤ (block f L i)^2 + t^2 := by
    rcases le_total (block f L i) 0 with l|l
    · rw [max_eq_right l, mul_zero]; positivity
    rw [max_eq_left l]
    nlinarith [sq_nonneg (block f L i - t)]
  have tot := sum_le_sum hle
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at tot
  unfold E at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  linarith

end

theorem main : H1 → H2 → OMA.R_oeis_a327239_R1_H1_R1_H1_R1.H2 := by
  intro edge good ε hε
  let f := fun i : ℕ => (kolakoski (2*i):ℝ) - kolakoski (2*i+1)
  have hf (i : ℕ) : -1 ≤ f i ∧ f i ≤ 1 := by
    have vals := OMA.R_oeis_a327239_R1.H2_holds
    unfold f
    rcases (vals (2*i)).1 with a|a <;> rcases (vals (2*i+1)).1 with c|c <;>
      norm_num [a,c]
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (show 0 < ε^2 by positivity) (show (3:ℝ)/4 < 1 by norm_num)
  obtain ⟨n,A,energy⟩ := decrease edge f hf good r
  let L : ℕ := 2^n
  have lp : 0 < (L:ℝ) := by unfold L; positivity
  let δ := (ε^2-(3/4)^r)*(L:ℝ)^2
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hr) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt (A/δ)
  refine ⟨L,by unfold L; positivity,?_⟩
  filter_upwards [energy,eventually_ge_atTop M] with m hm ge
  have slack := (div_lt_iff₀ hδ).mp (hM.trans_le (by exact_mod_cast ge : (M:ℝ) ≤ m))
  change E f L m ≤ (3/4)^r * (L:ℝ)^2 * m + A at hm
  dsimp only [δ] at slack
  have h : E f L m ≤ (m:ℝ)*((L:ℝ)*ε)^2 := by linarith
  rw [show (L:ℝ)*(ε*m) = m*((L:ℝ)*ε) by ring]
  exact clip f L m (L*ε) (by positivity) h

end OMA.R_oeis_a327239_R1_H1_R1_H1_R1_H2_R1
