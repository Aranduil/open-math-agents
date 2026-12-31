import OMAReductions.R_random_cluster_connectivity_positive_correlation_R3_H3_R1
import Mathlib

-- Reduction random-cluster-connectivity-positive-correlation.R3.H3.R1.H2.R1 of step random-cluster-connectivity-positive-correlation.R3.H3.R1.H2
-- Credit: @Magicalliuning, assisted by OpenAI Codex (GPT-6).
-- The cubic approximation is by @SimonkingCat. This continues the
-- finite-link split of #399736.
/-!
Short crossings cost at most an exponential factor in their support,
independent of the number of vertices of the graph. The first hypothesis
only concerns a lower bound on the mass of one event in bounded degree.
The second retains the mirror growth test on networks where every crossing
needs a number of edges linear in the number of copies, or none exists.
The chosen girth and activity are common to all base graphs and markings.
-/
namespace OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation

/-- Bounded degree and a single pivotal support give a uniform finite-energy bound. -/
def H1 : Prop :=
  ∀ q w : ℝ, 0 < q → q < 1 → 0 < w →
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ x, Nat.card {y // G.Adj x y} ≤ 4) →
    ∀ (a b c d : V) (R : Finset (Sym2 V)), R ⊆ G.edgeFinset →
    ¬ connectivityEvent c d R → connectivityEvent c d (insert s(a,b) R) →
    let M := partitionSum G q (fun _ => w)
    M (fun _ => True) ≤ C^(R.card+1) *
      M (fun A => ¬ connectivityEvent c d A ∧ connectivityEvent c d (insert s(a,b) A))

/-- Growth for networks without a short pivotal support. Here k is an arbitrary
fixed positive integer, chosen after r and before the number of copies. -/
def H2 : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → ∃ g : ℕ, ∀ N : ℕ, ∃ T : ℕ, N < T ∧
  let t : ℝ := T
  let read := fun (W : Type) (_ : Fintype W) (F : SimpleGraph W) (i j k l : W) =>
    let M := partitionSum F q (fun _ => q * t)
    let X := connectivityEvent i j
    let Y := connectivityEvent k l
    let Z := M (fun _ => True)
    let P := M X
    let S := M Y
    let L := M (fun u => X u ∧ Y u)
    let A := M (fun u => ¬Y u ∧ Y (insert s(i,j) u)) * Z
    (A, A + (1-q) * (P*S - L*Z), P, S)
  ∀ (m : ℕ) (B : SimpleGraph (Fin m)),
  (∀ v, Nat.card {u // B.Adj v u} = 3) →
  (∃ b : Fin m → Bool, ∀ u v, B.Adj u v → b u ≠ b v) →
  (∀ v (p : B.Walk v v), p.IsCycle → g ≤ p.length) →
  ∀ r : ℝ, 1 < r → ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧
  ∀ (I V : Type) [Fintype I] [fv : Fintype V] (G : SimpleGraph V)
    (i : V → I) (v : V → Fin m) (a b c d : V),
  Fintype.card I = 2^n →
  a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
  (Function.Bijective (fun x => (i x, v x))) →
  (∀ x y, i x = i y → (G.Adj x y ↔ B.Adj (v x) (v y))) →
  (∀ x y, G.Adj x y → i x ≠ i y → v x = v y) →
  (∀ x y w, G.Adj x y → G.Adj x w → i x ≠ i y → i x ≠ i w → y = w) →
  (∀ x y, x ∈ ({a,b,c,d} : Finset V) → G.Adj x y → i x = i y) →
  (∃ A : Finset (Fin m), A.card ≤ 4 ∧ ∀ x y, G.Adj x y → i x ≠ i y → v x ∈ A) →
  (∃ f : V → Bool, ∀ x y, G.Adj x y → f x ≠ f y) →
  i a = i b → i c = i d → i a ≠ i c → v a = v c → v b = v d →
  (∀ R ⊆ G.edgeFinset, ¬ connectivityEvent c d R → connectivityEvent c d (insert s(a,b) R) →
    Fintype.card I < k * (R.card + 1)) →
  let x := read V fv G a b c d
  x.2.2.1 = x.2.2.2 → x.2.1 ≤ r^(Fintype.card I) * x.1

lemma degree_four {I V : Type} [Fintype V] {m : ℕ} (B : SimpleGraph (Fin m))
    (hB : ∀ x, Nat.card {y // B.Adj x y} = 3)
    (G : SimpleGraph V) (i : V → I) (v : V → Fin m)
    (hj : Function.Bijective (fun x => (i x,v x)))
    (hin : ∀ x y, i x = i y → (G.Adj x y ↔ B.Adj (v x) (v y)))
    (hm : ∀ x y w, G.Adj x y → G.Adj x w → i x ≠ i y → i x ≠ i w → y = w)
    (x : V) : Nat.card {y // G.Adj x y} ≤ 4 := by
  let f : {y // G.Adj x y} → Option {y // B.Adj (v x) y} :=
    fun y => if h : i x = i y.val then some ⟨v y.val,(hin _ _ h).mp y.property⟩ else none
  have hf : Function.Injective f := by
    intro y w h
    by_cases hy : i x = i y.val
    · by_cases hw : i x = i w.val
      · simp only [f,dif_pos hy,dif_pos hw,Option.some.injEq] at h
        apply Subtype.ext
        apply hj.1
        exact Prod.ext (hy.symm.trans hw) (congrArg Subtype.val h)
      · unfold f at h
        rw [dif_pos hy,dif_neg hw] at h
        cases h
    by_cases hw : i x = i w.val
    · unfold f at h
      rw [dif_neg hy,dif_pos hw] at h
      cases h
    exact Subtype.ext (hm x _ _ y.property w.property hy hw)
  have h := Nat.card_le_card_of_injective f hf
  rw [Finite.card_option,hB] at h
  exact h

lemma payoff {A Z P S L C r q : ℝ}
    (hA : 0 ≤ A) (hZ : 0 ≤ Z) (hL : 0 ≤ L) (hS : 0 ≤ S)
    (hPZ : P ≤ Z) (hSZ : S ≤ Z) (hC : 1 ≤ C) (hCZ : Z ≤ C*A)
    (hR : 2*C ≤ r) (hq : 0 < q) (hq' : q < 1) :
    A*Z + (1-q)*(P*S-L*Z) ≤ r*(A*Z) := by
  have hp := mul_le_mul hPZ hSZ hS hZ
  have hs : P*S-L*Z ≤ Z*Z := by linarith only [hp,mul_nonneg hL hZ]
  have hsub : (1-q)*(P*S-L*Z) ≤ Z*Z :=
    (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hq'.le)).trans
      (mul_le_of_le_one_left (mul_nonneg hZ hZ) (by linarith only [hq]))
  have hw := mul_nonneg hA hZ
  linarith only [hsub,mul_le_mul_of_nonneg_right hCZ hZ,
    mul_le_mul_of_nonneg_right hC hw,mul_le_mul_of_nonneg_right hR hw]

lemma power_payoff {C r : ℝ} (hC : 1 ≤ C) (hr : 1 < r) {k t N : ℕ}
    (hk : 2*C < r^k) (ht : 0 < t) (hN : k*t ≤ N) :
    2*C^t ≤ r^N := by
  calc
    _ ≤ 2^t*C^t := mul_le_mul_of_nonneg_right
      (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht)
      (pow_nonneg (zero_le_one.trans hC) _)
    _ = (2*C)^t := (mul_pow _ _ _).symm
    _ ≤ (r^k)^t := pow_le_pow_left₀ (by linarith only [hC]) hk.le _
    _ ≤ _ := by rw [← pow_mul];exact pow_le_pow_right₀ hr.le hN

lemma mass_nonneg {V : Type} [Fintype V] (G : SimpleGraph V)
    {q w : ℝ} (hq : 0 < q) (hw : 0 < w) (P : Finset (Sym2 V) → Prop) :
    0 ≤ partitionSum G q (fun _ => w) P := by
  exact sum_nonneg fun A _ =>
    mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun _ _ => hw.le)

lemma mass_le {V : Type} [Fintype V] (G : SimpleGraph V)
    {q w : ℝ} (hq : 0 < q) (hw : 0 < w) (P : Finset (Sym2 V) → Prop) :
    partitionSum G q (fun _ => w) P ≤ partitionSum G q (fun _ => w) (fun _ => True) := by
  unfold partitionSum
  apply sum_le_sum_of_subset_of_nonneg
  · intro A hA
    simp only [mem_filter] at hA ⊢
    exact ⟨hA.1,trivial⟩
  exact fun A _ _ => mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun _ _ => hw.le)

theorem main : H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1.H2 := by
  intro h₁ h₂ q hq hq'
  obtain ⟨g,hg⟩ := h₂ q hq hq'
  refine ⟨g,fun N => ?_⟩
  obtain ⟨T,hT,h⟩ := hg N
  have hw : 0 < q*(T : ℝ) := mul_pos hq (by exact_mod_cast (Nat.zero_le N).trans_lt hT)
  obtain ⟨C,hC,hcost⟩ := h₁ q _ hq hq' hw
  refine ⟨T,hT,?_⟩
  intro t read m B hb hbi hgirth r hr
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*C) hr
  have hkp : 0 < k := by
    by_contra! hc
    rw [Nat.eq_zero_of_le_zero hc,pow_zero] at hk
    linarith
  obtain ⟨n,hn,hbound⟩ := h m B hb hbi hgirth r hr k hkp
  refine ⟨n,hn,?_⟩
  intro I V _ _ G i v a b c d hN h1 h2 h3 h4 h5 h6 hj hin he hm hu hA hf hi hi' hne hv hv' x hbal
  by_cases hall : ∀ R ⊆ G.edgeFinset, ¬ connectivityEvent c d R →
      connectivityEvent c d (insert s(a,b) R) → Fintype.card I < k * (R.card + 1)
  · exact hbound I V G i v a b c d hN h1 h2 h3 h4 h5 h6 hj hin he hm hu hA hf hi hi' hne hv hv' hall hbal
  push Not at hall
  obtain ⟨R,hR,hno,hy,hsmall⟩ := hall
  have hc := hcost V G (degree_four B hb G i v hj hin hm) a b c d R hR hno hy
  have hp := power_payoff hC hr hk (Nat.succ_pos R.card) hsmall
  have hc' : 1 ≤ C^(R.card+1) := one_le_pow₀ hC
  exact payoff (mass_nonneg G hq hw _) (mass_nonneg G hq hw _) (mass_nonneg G hq hw _)
    (mass_nonneg G hq hw _)
    (mass_le G hq hw _) (mass_le G hq hw _) hc' hc hp hq hq'

end OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1
