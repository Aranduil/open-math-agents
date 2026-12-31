import OMAReductions.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R1_H2_R1
import Mathlib

/-!
Paired states for the bond comparison on rings of 4k sites

What is proved. Let L ≥ 4 be a multiple of 4 and c > 0. Let y be a unit vector on the
Fock space supported on states with L/2 occupied sites of each spin. Let D(y) be its
centered interaction expectation and B_j(y) the expectation of the hopping operator on
bond j, summed over both directions and both spins. Put d = min(0, 4D(y)/L) and
r = √(1−d²). Assume that ∑ B_j(y) ≤ L r or that
∑ max(0, c + B_j(y))² ≤ (L/2)((c+2r)² + c²). Then there are unit vectors z, w with
the same support condition and a θ in [0,1] such that θD(z) + (1−θ)D(w) ≤ D(y) and
∑ max(0, c + B_j(y))² is at most the same mixture of the sums
∑ max(0, c + P_j)² for z and w, where P_j averages B over the bonds with the parity of j.
The proof uses z = w and θ = 1.

Scope
This is H1 of the reduction. It does not prove H2, which concerns the states with
∑ B_j(y) > L r at the thresholds c where the second inequality fails. It does not
prove the parent step or the conjecture on bond alternation.
Under the second assumption the inequality for the clipped squares is the assumption
itself, and what is proved is that a balanced state z attains its right-hand side with
D(z) ≤ D(y). Under the first assumption the bound on the clipped squares is proved too.

Credit
The question is from E. H. Lieb and B. Nachtergaele, Stability of the Peierls instability
for ring-shaped molecules (1995). They proved period two of a minimizer for L = 4k+2,
proved it for the moduli of the hoppings at flux π for L = 4k, and proved asymptotic
results for the zero-flux problem. T. Kennedy and E. H. Lieb, Proof of the Peierls
instability in one dimension (1987), proved period two for quadratic elastic energy
without repulsion. The state z is a product over disjoint pairs of sites of two-electron
states of the kind found in the two-site Hubbard model, which D. J. Carrascal, J. Ferrer,
J. C. Smith and K. Burke review in The Hubbard dimer: a density functional case study
of a many-body problem (2015). The comparison to be proved is a step of the parent
reduction. No priority is claimed.

Outline
Write Q_j for four times the centered interaction at site j, so ∑ Q_j = 4D.
For one spin and consecutive sites i, j, k, three orthonormal vectors and Bessel's
inequality give h_ij² + h_jk² + Q_j² ≤ 1 for the hopping expectations h.
Adding both spins and summing over the ring gives ∑ B_j² ≤ 2 L r².
A state built from the pairs (0,1), (2,3), … has Q_j = d at every site, B_j = 2r
inside the pairs and B_j = 0 between them. Its clipped sum is (L/2)((c+2r)² + c²).
If ∑ B_j(y) ≤ L r, expanding ∑ (c + B_j(y))² gives at most this number.
-/

namespace PairBound

open Matrix OMA.S_peierls_hubbard_antiaromatic_rings_bond_alternation

noncomputable section

variable {L : ℕ}

def unitState (x : State L → ℝ) : Prop :=
  x ⬝ᵥ x = 1 ∧ ∀ s, x s ≠ 0 → ∀ σ : Fin 2,
    (Finset.univ.filter fun j => s σ j = true).card = L / 2

def D (x : State L → ℝ) : ℝ :=
  x ⬝ᵥ (∑ j : Fin L, (number 0 j - (1 / 2 : ℝ) • 1) *
    (number 1 j - (1 / 2 : ℝ) • 1)) *ᵥ x

def hop (x : State L → ℝ) (σ : Fin 2) (i j : Fin L) : ℝ :=
  x ⬝ᵥ (create σ j * annih σ i + create σ i * annih σ j) *ᵥ x

def B (x : State L → ℝ) (i : Fin L) : ℝ := ∑ σ, hop x σ i (next i)

def S (i : Fin L) := Finset.univ.filter fun j : Fin L => j.val % 2 = i.val % 2
def P (x : State L → ℝ) (i : Fin L) := (∑ j ∈ S i, B x j) / ((S i).card : ℝ)
def A (c : ℝ) (x : State L → ℝ) := ∑ j, max 0 (c + P x j) ^ 2

def comparison (c : ℝ) (y : State L → ℝ) : Prop :=
  ∃ z w : State L → ℝ, unitState z ∧ unitState w ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
    θ * D z + (1-θ) * D w ≤ D y ∧
    (∑ j, max 0 (c + B y j) ^ 2) ≤ θ * A c z + (1-θ) * A c w

def depth (y : State L → ℝ) := min 0 (4 * D y / L)
def radius (y : State L → ℝ) := Real.sqrt (1 - depth y ^ 2)

def toggle (σ : Fin 2) (j : Fin L) (s : State L) : State L :=
  Function.update s σ (Function.update (s σ) j (!s σ j))

@[simp] lemma at_toggle (σ : Fin 2) (j : Fin L) (s : State L) :
    toggle σ j s σ j = !s σ j := by simp [toggle]

lemma untouched (σ τ : Fin 2) (j i : Fin L) (s : State L)
    (h : τ ≠ σ ∨ i ≠ j) : toggle σ j s τ i = s τ i := by
  by_cases he : τ = σ
  · subst τ
    simp [toggle, h.resolve_left (not_not.mpr rfl)]
  · simp [toggle, he]

@[simp] lemma twice (σ : Fin 2) (j : Fin L) (s : State L) :
    toggle σ j (toggle σ j s) = s := by
  funext τ i
  by_cases h : τ = σ ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have hh : τ ≠ σ ∨ i ≠ j := not_and_or.mp h
    rw [untouched _ _ _ _ _ hh, untouched _ _ _ _ _ hh]

lemma sum_toggle (σ : Fin 2) (j : Fin L) (f : State L → ℝ) :
    (∑ s, f (toggle σ j s)) = ∑ s, f s :=
  Equiv.sum_comp (⟨toggle σ j, toggle σ j, twice σ j, twice σ j⟩ : State L ≃ State L) f

lemma sign_sq (s : State L) (σ : Fin 2) (j : Fin L) :
    jwSign s σ j * jwSign s σ j = 1 := by
  unfold jwSign
  rw [← mul_pow]
  simp

lemma sign_toggle (s : State L) (σ : Fin 2) (j i : Fin L) :
    jwSign (toggle σ j s) σ i = (if j < i then -1 else 1) * jwSign s σ i := by
  let a := (σ,j)
  let f (t : State L) (p : Fin 2 × Fin L) : ℝ :=
    if t p.1 p.2 = true ∧ (p.1 < σ ∨ (p.1 = σ ∧ p.2 < i)) then -1 else 1
  have e (t : State L) : jwSign t σ i = ∏ p, f t p := by
    simp only [jwSign, f, ← Finset.prod_filter, Finset.prod_const]
  have eo : (∏ p ∈ Finset.univ.erase a, f (toggle σ j s) p) =
      ∏ p ∈ Finset.univ.erase a, f s p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hn : p.1 ≠ σ ∨ p.2 ≠ j := by
      apply not_and_or.mp
      exact fun h => (Finset.mem_erase.mp hp).1 (Prod.ext h.1 h.2)
    simp only [f, untouched σ p.1 j p.2 s hn]
  rw [e, e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ (f s) (Finset.mem_univ a), eo, ← mul_assoc]
  congr 1
  by_cases h : j < i <;> cases hs : s σ j <;> simp [a, f, h, hs]

lemma annih_apply (x : State L → ℝ) (σ : Fin 2) (j : Fin L) (s : State L) :
    (annih σ j *ᵥ x) s = if s σ j then 0 else jwSign s σ j * x (toggle σ j s) := by
  have e (t : State L) : annih σ j s t =
      if t = toggle σ j s then (if s σ j then 0 else jwSign s σ j) else 0 := by
    have aux : (t σ j = true ∧ s = Function.update t σ (Function.update (t σ) j false)) ↔
        (t = toggle σ j s ∧ s σ j = false) := by
      constructor
      · rintro ⟨ht, he⟩
        have h : s = toggle σ j t := by simpa [toggle, ht] using he
        rw [h, twice, at_toggle, ht]
        exact ⟨rfl,rfl⟩
      · rintro ⟨rfl, hs⟩
        refine ⟨by simp [hs], ?_⟩
        simp [toggle, hs]
    unfold annih
    simp only [aux]
    by_cases h : t = toggle σ j s
    · subst t
      rw [sign_toggle]
      cases s σ j <;> simp
    · simp [h]
  simp only [mulVec, dotProduct, e, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

lemma number_apply (x : State L → ℝ) (σ : Fin 2) (j : Fin L) (s : State L) :
    (number σ j *ᵥ x) s = if s σ j then x s else 0 := by
  rw [number, ← mulVec_mulVec]
  change (∑ t, annih σ j t s * (annih σ j *ᵥ x) t) = _
  cases h : s σ j
  · simp [annih, h]
  · have eq : Function.update s σ (Function.update (s σ) j false) = toggle σ j s := by
      simp [toggle, h]
    simp only [annih, h, true_and, eq, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [annih_apply, at_toggle, h, sign_toggle, twice]
    simp [← mul_assoc, sign_sq]

def pol (b : Bool) : ℝ := if b then 1 else -1
def q (s : State L) (i : Fin L) := pol (s 0 i) * pol (s 1 i)
def Q (x : State L → ℝ) (i : Fin L) := ∑ s, q s i * (x s * x s)

lemma mv_sum {ι : Type} (f : ι → Matrix (State L) (State L) ℝ) (x : State L → ℝ)
    (s : Finset ι) : (∑ i ∈ s, f i) *ᵥ x = ∑ i ∈ s, f i *ᵥ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mulVec, ih]

lemma interaction (x : State L → ℝ) : 4 * D x = ∑ i, Q x i := by
  simp only [D, mv_sum, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mulVec_mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    number_apply, q, pol]
  cases s 0 i <;> cases s 1 i <;> norm_num <;> ring

def V (x : State L → ℝ) (σ : Fin 2) (i : Fin L) (t : State L × Bool) : ℝ :=
  if t.1 σ i = t.2 then jwSign t.1 σ i * x (toggle σ i t.1) else 0
def W (x : State L → ℝ) (σ : Fin 2) (i : Fin L) (t : State L × Bool) : ℝ :=
  -pol t.2 * V x σ i t

lemma expandV (x : State L → ℝ) (σ : Fin 2) (i : Fin L) (z : State L × Bool → ℝ) :
    V x σ i ⬝ᵥ z =
      ∑ s, (jwSign s σ i * x s) * z (toggle σ i s, !s σ i) := by
  rw [dotProduct, Fintype.sum_prod_type, ← sum_toggle σ i]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases he : s σ i <;> simp [V, ite_mul, sign_toggle, he]

lemma normV (x : State L → ℝ) (σ : Fin 2) (i : Fin L) :
    V x σ i ⬝ᵥ V x σ i = x ⬝ᵥ x := by
  rw [expandV, dotProduct]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [V, sign_toggle, mul_mul_mul_comm (jwSign s σ i) (x s) (jwSign s σ i) (x s),
    sign_sq]

lemma normW (x : State L → ℝ) (σ : Fin 2) (i : Fin L) :
    W x σ i ⬝ᵥ W x σ i = x ⬝ᵥ x := by
  rw [← normV x σ i]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [W, pol]
  split <;> ring

lemma commute (s : State L) (σ : Fin 2) {i j : Fin L} (h : i ≠ j) :
    toggle σ i (toggle σ j s) = toggle σ j (toggle σ i s) := by
  funext τ k
  by_cases hs : τ = σ
  · subst τ
    by_cases hk : k = i
    · subst k
      simp only [at_toggle, untouched σ σ j i _ (.inr h)]
    · by_cases hl : k = j
      · subst k
        simp only [at_toggle, untouched σ σ i j _ (.inr hk)]
      · simp only [untouched σ σ i k _ (.inr hk), untouched σ σ j k _ (.inr hl)]
  · simp only [untouched σ τ _ k _ (.inl hs)]

lemma crossV (x y : State L → ℝ) (σ : Fin 2) {i j : Fin L} (h : i ≠ j) :
    V x σ i ⬝ᵥ V y σ j =
      ∑ s, if s σ i = s σ j then 0 else
        (if i < j then -1 else 1) * jwSign s σ i * jwSign s σ j *
          x s * y (toggle σ j (toggle σ i s)) := by
  rw [expandV]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [V, untouched σ σ i j _ (.inr h.symm), sign_toggle]
  cases s σ i <;> cases s σ j <;> simp <;> split <;> ring

lemma orth (x f : State L → ℝ) (σ : Fin 2) {i j : Fin L} (h : i ≠ j)
    (hi : ∀ s, f (toggle σ i s) = f s) (hj : ∀ s, f (toggle σ j s) = f s) :
    V x σ i ⬝ᵥ V (fun s => f s * x s) σ j = 0 := by
  let y := fun s => f s * x s
  have eq : V x σ i ⬝ᵥ V y σ j = -(V y σ j ⬝ᵥ V x σ i) := by
    rw [crossV x y σ h, crossV y x σ h.symm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [y, hi, hj, commute s σ h, eq_comm (a := s σ j) (b := s σ i)]
    rcases lt_or_gt_of_ne h with he | he
    · simp only [if_pos he, if_neg (not_lt.mpr he.le)]
      split <;> ring
    · simp only [if_pos he, if_neg (not_lt.mpr he.le)]
      split <;> ring
  rw [dotProduct_comm (V y σ j)] at eq
  change V x σ i ⬝ᵥ V y σ j = 0
  linarith only [eq]

lemma orthV (x : State L → ℝ) (σ : Fin 2) {i j : Fin L} (h : i ≠ j) :
    V x σ i ⬝ᵥ V x σ j = 0 := by
  simpa using orth x (fun _ => 1) σ h (fun _ => rfl) (fun _ => rfl)

lemma hop_dot (x : State L → ℝ) (σ : Fin 2) {i j : Fin L} (h : i ≠ j) :
    hop x σ i j = W x σ i ⬝ᵥ V x σ j := by
  have e : hop x σ i j =
      (annih σ j *ᵥ x) ⬝ᵥ (annih σ i *ᵥ x) + (annih σ i *ᵥ x) ⬝ᵥ (annih σ j *ᵥ x) := by
    simp only [hop, add_mulVec, dotProduct_add, ← mulVec_mulVec, create,
      dotProduct_mulVec x, vecMul_transpose]
  rw [e, ← add_zero (W x σ i ⬝ᵥ V x σ j), ← orthV x σ h]
  simp only [dotProduct, ← Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_bool]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [annih_apply, W, V, pol]
  cases s σ i <;> cases s σ j <;> simp
  ring

def other (σ : Fin 2) : Fin 2 := if σ = 0 then 1 else 0
def auxV (x : State L → ℝ) (σ : Fin 2) (i : Fin L) :=
  V (fun s => pol (s (other σ) i) * x s) σ i

lemma orth_aux (x : State L → ℝ) (σ : Fin 2) {i j : Fin L} (h : i ≠ j) :
    V x σ i ⬝ᵥ auxV x σ j = 0 := by
  have hn : other σ ≠ σ := by fin_cases σ <;> decide
  apply orth x (fun s => pol (s (other σ) j)) σ h <;>
    intro s <;> rw [untouched _ _ _ _ _ (.inl hn)]

lemma norm_aux (x : State L → ℝ) (σ : Fin 2) (i : Fin L) :
    auxV x σ i ⬝ᵥ auxV x σ i = x ⬝ᵥ x := by
  rw [auxV, normV]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [pol]
  split <;> ring

lemma Q_dot (x : State L → ℝ) (σ : Fin 2) (i : Fin L) :
    Q x i = W x σ i ⬝ᵥ auxV x σ i := by
  rw [dotProduct_comm, auxV, expandV]
  refine Finset.sum_congr rfl fun s _ => ?_
  have p : -pol (!s σ i) = pol (s σ i) := by cases s σ i <;> simp [pol]
  have u : q s i = pol (s σ i) * pol (s (other σ) i) := by
    fin_cases σ <;> simp [q, other, mul_comm]
  simp only [W, p, V, at_toggle, if_true, twice, sign_toggle, lt_self_iff_false, if_false,
    one_mul, u]
  calc
    _ = pol (s σ i) * pol (s (other σ) i) * (x s * x s) * (jwSign s σ i * jwSign s σ i) := by rw [sign_sq, mul_one]
    _ = _ := by ring

lemma three_bound {α : Type} [Fintype α] (v a b c : α → ℝ)
    (hv : v ⬝ᵥ v = 1) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : c ⬝ᵥ c = 1)
    (hab : a ⬝ᵥ b = 0) (hac : a ⬝ᵥ c = 0) (hbc : b ⬝ᵥ c = 0) :
    (v ⬝ᵥ a)^2 + (v ⬝ᵥ b)^2 + (v ⬝ᵥ c)^2 ≤ 1 := by
  let z := v - (v ⬝ᵥ a) • a - (v ⬝ᵥ b) • b - (v ⬝ᵥ c) • c
  have hz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [z, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm a v, dotProduct_comm b v, dotProduct_comm c v, dotProduct_comm b a,
    dotProduct_comm c a, dotProduct_comm c b, hv, ha, hb, hc, hab, hac, hbc] at hz
  linarith only [hz]

lemma star (x : State L → ℝ) (hx : x ⬝ᵥ x = 1) (σ : Fin 2)
    {i j k : Fin L} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    hop x σ i j ^ 2 + hop x σ j k ^ 2 + Q x j ^ 2 ≤ 1 := by
  have h : hop x σ i j = hop x σ j i := by unfold hop; rw [add_comm]
  rw [h, hop_dot x σ hij.symm, hop_dot x σ hjk, Q_dot x σ]
  exact three_bound _ _ _ _ ((normW _ _ _).trans hx) ((normV _ _ _).trans hx)
    ((normV _ _ _).trans hx) ((norm_aux _ _ _).trans hx)
    (orthV _ _ hik) (orth_aux _ _ hij) (orth_aux _ _ hjk.symm)

lemma rot (i : Fin L) : (next i).val = i.val + 1 ∨
    ((next i).val = 0 ∧ i.val + 1 = L) := by
  change (i.val + 1) % L = i.val + 1 ∨ ((i.val + 1) % L = 0 ∧ i.val + 1 = L)
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with h | h
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · change i.val + 1 = L at h
    exact Or.inr ⟨by rw [h, Nat.mod_self], h⟩

lemma rotate_sum {R : Type} [AddCommMonoid R] (f : Fin L → R) :
    ∑ i, f (next i) = ∑ i, f i := by
  let prev (i : Fin L) : Fin L := ⟨if i.val = 0 then L-1 else i.val-1, by split <;> omega⟩
  have h (i : Fin L) : prev (next i) = i := by
    have he := rot i
    apply Fin.ext
    dsimp [prev]
    split <;> omega
  have h' (i : Fin L) : next (prev i) = i := by
    have he := rot (prev i)
    have v : (prev i).val = if i.val = 0 then L-1 else i.val-1 := rfl
    split at v <;> omega
  exact Equiv.sum_comp (⟨next,prev,h,h'⟩ : Fin L ≃ Fin L) f

lemma spin_sum (f : Fin 2 → ℝ) : ∑ i, f i = f 0 + f 1 := by
  have e : (Finset.univ : Finset (Fin 2)) = {0,1} := by
    ext i
    fin_cases i <;> decide
  rw [e, Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
    Finset.sum_singleton]

lemma local_bound (hL : 4 ≤ L) (x : State L → ℝ) (hx : x ⬝ᵥ x = 1) (i : Fin L) :
    B x i ^ 2 + B x (next i) ^ 2 + 4 * Q x (next i) ^ 2 ≤ 4 := by
  have hi := rot i
  have hj := rot (next i)
  have h (σ : Fin 2) := star x hx σ (i := i) (j := next i) (k := next (next i))
    (by omega) (by omega) (by omega)
  simp only [B, spin_sum]
  nlinarith only [h 0, h 1, sq_nonneg (hop x 0 i (next i) - hop x 1 i (next i)),
    sq_nonneg (hop x 0 (next i) (next (next i)) - hop x 1 (next i) (next (next i)))]

lemma strength (hL : 4 ≤ L) (x : State L → ℝ) (hx : x ⬝ᵥ x = 1) :
    depth x ^ 2 ≤ 1 ∧ (∑ i, B x i ^ 2) ≤ 2 * L * radius x ^ 2 := by
  have hn : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => local_bound hL x hx i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin] at h
  rw [rotate_sum (fun i => B x i ^ 2), rotate_sum (fun i => Q x i ^ 2)] at h
  have hq : (L : ℝ) * depth x ^ 2 ≤ ∑ i, Q x i ^ 2 := by
    rcases le_total 0 (4 * D x / L) with he | he
    · rw [depth, min_eq_left he, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have heq : ∑ i, Q x i = depth x * L := by
      rw [depth, min_eq_right he, div_mul_cancel₀ _ hn.ne', interaction]
    have H : 0 ≤ ∑ i, (Q x i ^ 2 - 2 * depth x * Q x i + depth x ^ 2) :=
      Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (Q x i - depth x)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, heq,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at H
    linarith only [H]
  have hb : 0 ≤ ∑ i, B x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd : depth x ^ 2 ≤ 1 := (mul_le_mul_iff_right₀ hn).mp (by linarith only [h,hq,hb])
  refine ⟨hd, ?_⟩
  rw [radius, Real.sq_sqrt (sub_nonneg.mpr hd)]
  linarith only [h,hq]

def pairs (L : ℕ) := Finset.univ.filter fun i : Fin L => i.val % 2 = 0

lemma successor {i : Fin L} (h4 : L % 4 = 0) (hi : i ∈ pairs L) :
    (next i).val = i.val + 1 := by
  have he := (Finset.mem_filter.mp hi).2
  have := rot i
  omega

lemma pair_sum {R : Type} [AddCommMonoid R] (h4 : L % 4 = 0) (f : Fin L → R) :
    ∑ i, f i = ∑ i ∈ pairs L, (f i + f (next i)) := by
  let p := fun i : Fin L => i.val % 2 = 0
  have e : (∑ i ∈ pairs L, f (next i)) =
      ∑ i ∈ Finset.univ.filter (fun j => ¬ p j), f i := by
    rw [pairs, Finset.sum_filter, Finset.sum_filter,
      ← rotate_sum (fun i => if ¬ p i then f i else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := rot i
    have he : i.val % 2 = 0 ↔ ¬ p (next i) := by dsimp [p]; omega
    simp only [he]
  rw [Finset.sum_add_distrib, e]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ p f).symm

lemma n_pairs (h4 : L % 4 = 0) : L = (pairs L).card * 2 := by
  simpa using pair_sum h4 (fun _ => (1 : ℕ))

def valid (s : State L) : Prop :=
  ∀ i ∈ pairs L, ∀ σ : Fin 2, s σ i ≠ s σ (next i)

lemma balanced (h4 : L % 4 = 0) {s : State L} (hs : valid s) (σ : Fin 2) :
    (Finset.univ.filter fun j => s σ j = true).card = L / 2 := by
  have h := pair_sum h4 (fun j => if s σ j then 1 else (0 : ℕ))
  have e : (∑ i ∈ pairs L, ((if s σ i then 1 else (0 : ℕ)) +
      (if s σ (next i) then 1 else 0))) = (pairs L).card := by
    rw [Finset.sum_congr (s₂ := pairs L) (g := fun _ => (1 : ℕ)) rfl]
    · simp
    · intro i hi
      have hu := hs i hi σ
      cases he : s σ i <;> cases hf : s σ (next i) <;> simp_all
  rw [e, ← Finset.sum_filter] at h
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  have := n_pairs h4
  omega

lemma q_next {s : State L} (hs : valid s) {i : Fin L} (hi : i ∈ pairs L) :
    q s (next i) = q s i := by
  have e (σ : Fin 2) : s σ (next i) = !s σ i := by
    have hu := hs i hi σ
    cases he : s σ i <;> cases hf : s σ (next i) <;> simp_all
  rw [q, q, e, e]
  cases s 0 i <;> cases s 1 i <;> simp [pol]

open scoped Classical in
def amp (d : ℝ) (s : State L) : ℝ :=
  if valid s then ∏ i ∈ pairs L, Real.sqrt (1 + d * q s i) else 0

lemma supported {z : State L → ℝ} {b d : ℝ} (hz : ∀ s, z s = b * amp d s)
    {s : State L} (hs : z s ≠ 0) : valid s := by
  by_contra he
  simp [hz, amp, he] at hs

lemma trial (h4 : L % 4 = 0) {d : ℝ} (hd : d ≤ 0) :
    ∃ z : State L → ℝ, unitState z ∧ ∃ b : ℝ, ∀ s, z s = b * amp d s := by
  let s : State L := fun σ i => decide (i.val % 2 = σ.val)
  have hs : valid s := by
    intro i hi σ
    have he := (Finset.mem_filter.mp hi).2
    simp [s, successor h4 hi, he, Nat.add_mod]
    omega
  have hp : 0 < amp d s := by
    rw [amp, if_pos hs]
    refine Finset.prod_pos fun i hi => Real.sqrt_pos.mpr ?_
    have he := (Finset.mem_filter.mp hi).2
    simp [q, pol, s, he]
    linarith
  let x : State L → ℝ := amp d
  have hpos : 0 < x ⬝ᵥ x :=
    lt_of_lt_of_le (mul_pos hp hp) (Finset.single_le_sum (f := fun t => x t * x t)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ s))
  let b := (Real.sqrt (x ⬝ᵥ x))⁻¹
  let z := b • x
  have hz (t : State L) : z t = b * amp d t := rfl
  refine ⟨z, ⟨?_, fun t ht => balanced h4 (supported hz ht)⟩, b, hz⟩
  dsimp only [z, b]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, ← sq, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

lemma adjacent_sign (s : State L) (σ : Fin 2) {i j : Fin L}
    (h : j.val = i.val + 1) :
    jwSign (toggle σ i s) σ j = pol (s σ i) * jwSign s σ i := by
  have e (t : State L) (ht : t σ i = false) : jwSign t σ j = jwSign t σ i := by
    unfold jwSign
    congr 2
    ext p
    simp only [Finset.mem_filter]
    by_cases he : p.1 = σ ∧ p.2 = i
    · simp [he.1, he.2, ht]
    · have hh : (p.1 < σ ∨ p.1 = σ ∧ p.2 < j) ↔ (p.1 < σ ∨ p.1 = σ ∧ p.2 < i) := by
        omega
      rw [hh]
  cases hs : s σ i
  · rw [sign_toggle, e s hs, if_pos (show i < j by omega)]
    rfl
  · rw [e _ (by simp [hs]), sign_toggle]
    simp [pol]

lemma pair_hop (x : State L → ℝ) (σ : Fin 2) {i j : Fin L}
    (h : j.val = i.val + 1) :
    hop x σ i j = ∑ s, if s σ i = s σ j then 0 else
      x s * x (toggle σ j (toggle σ i s)) := by
  have hn : i ≠ j := by omega
  have e : W x σ i ⬝ᵥ V x σ j =
      V x σ i ⬝ᵥ (fun t => -pol t.2 * V x σ j t) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold W
    ring
  rw [hop_dot x σ hn, e, expandV]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [V, untouched σ σ i j _ (.inr hn.symm), adjacent_sign s σ h]
  have u := sign_sq s σ i
  cases s σ i <;> cases s σ j <;> simp [pol] <;>
    rw [mul_mul_mul_comm, u, one_mul]

lemma disjoint_pairs (h4 : L % 4 = 0) {i j : Fin L} (hi : i ∈ pairs L) (hj : j ∈ pairs L)
    (hne : j ≠ i) :
    j ≠ next i ∧ next j ≠ i ∧ next j ≠ next i := by
  have hu := (Finset.mem_filter.mp hi).2
  have hv := (Finset.mem_filter.mp hj).2
  have he := successor h4 hi
  have hf := successor h4 hj
  omega

lemma swap_valid (h4 : L % 4 = 0) {s : State L} (hs : valid s) {i : Fin L}
    (hi : i ∈ pairs L) (σ : Fin 2) : valid (toggle σ (next i) (toggle σ i s)) := by
  intro j hj τ
  have hu := hs j hj τ
  by_cases he : τ = σ
  · subst τ
    by_cases hn : j = i
    · subst j
      have hv := successor h4 hi
      have hne : i ≠ next i := by omega
      simp only [at_toggle, untouched σ σ (next i) i _ (.inr hne),
        untouched σ σ i (next i) _ (.inr hne.symm)]
      simpa using hu
    · obtain ⟨h₁,h₂,h₃⟩ := disjoint_pairs h4 hi hj hn
      rw [untouched _ _ _ _ _ (.inr h₁), untouched _ _ _ _ _ (.inr hn),
        untouched _ _ _ _ _ (.inr h₃), untouched _ _ _ _ _ (.inr h₂)]
      exact hu
  · simpa only [untouched σ τ _ _ _ (.inl he)] using hu

lemma swap_factor {d : ℝ} (hd : d ^ 2 ≤ 1) (s : State L) (σ : Fin 2)
    {i j : Fin L} (hne : i ≠ j) :
    Real.sqrt (1-d^2) * Real.sqrt (1+d*q (toggle σ j (toggle σ i s)) i) =
      (1-d*q s i) * Real.sqrt (1+d*q s i) := by
  have he : q (toggle σ j (toggle σ i s)) i = -q s i := by
    simp only [q, untouched σ _ j i _ (.inr hne)]
    fin_cases σ <;> cases h₀ : s 0 i <;> cases h₁ : s 1 i <;> simp [toggle, pol, h₀, h₁]
  have hq : q s i ^ 2 = 1 := by
    cases h₀ : s 0 i <;> cases h₁ : s 1 i <;> norm_num [q, pol, h₀, h₁]
  have hm : (d*q s i)^2 ≤ 1 := by rw [mul_pow, hq, mul_one]; exact hd
  have hp : 0 ≤ 1-d*q s i := by nlinarith [sq_nonneg (d*q s i - 1)]
  have hf : 1-d^2 = (1-d*q s i)*(1+d*q s i) := by
    nlinarith only [congrArg (fun a => d^2 * a) hq]
  rw [he, mul_neg, ← sub_eq_add_neg, hf, Real.sqrt_mul hp, mul_right_comm,
    ← sq, Real.sq_sqrt hp]

lemma swap_amp {d : ℝ} (hd : d^2 ≤ 1) (h4 : L % 4 = 0) {s : State L} (hs : valid s)
    {i : Fin L} (hi : i ∈ pairs L) (σ : Fin 2) :
    Real.sqrt (1-d^2) * amp d (toggle σ (next i) (toggle σ i s)) =
      (1-d*q s i) * amp d s := by
  have hu := successor h4 hi
  let f (t : State L) (j : Fin L) := Real.sqrt (1 + d * q t j)
  let t := toggle σ (next i) (toggle σ i s)
  have e : (∏ j ∈ (pairs L).erase i, f t j) = ∏ j ∈ (pairs L).erase i, f s j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    obtain ⟨hn,hj'⟩ := Finset.mem_erase.mp hj
    have he := (disjoint_pairs h4 hi hj' hn).1
    simp only [f, q, t, untouched σ _ (next i) j _ (.inr he), untouched σ _ i j _ (.inr hn)]
  rw [amp, if_pos (swap_valid h4 hs hi σ), amp, if_pos hs]
  change _ * (∏ j ∈ pairs L, f t j) = _ * (∏ j ∈ pairs L, f s j)
  rw [← Finset.mul_prod_erase _ (f t) hi, ← Finset.mul_prod_erase _ (f s) hi, e,
    ← mul_assoc, ← mul_assoc]
  exact congrArg (fun a => a * ∏ j ∈ (pairs L).erase i, f s j)
    (swap_factor hd s σ (i := i) (j := next i) (by omega))

lemma equality_case (u v w d r : ℝ) (hr : r^2 = 1-d^2)
    (he : r*u + 2*d*w = 2) (hb : u^2 + v^2 + 4*w^2 ≤ 4) :
    u = 2*r ∧ v = 0 ∧ w = d := by
  have h : (u-2*r)^2 + v^2 + 4*(w-d)^2 ≤ 0 := by linarith only [hr, he, hb]
  have hu := sq_nonneg (u-2*r)
  have hv := sq_nonneg v
  have hw := sq_nonneg (w-d)
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
    sq_eq_zero_iff.mp (by linarith), sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩

lemma attain (hL : 4 ≤ L) (h4 : L % 4 = 0) {d b : ℝ} (hd : d^2 ≤ 1)
    {z : State L → ℝ} (hu : z ⬝ᵥ z = 1) (hz : ∀ s, z s = b * amp d s)
    {i : Fin L} (hi : i ∈ pairs L) :
    B z i = 2*Real.sqrt (1-d^2) ∧ B z (next i) = 0 ∧ Q z i = d ∧ Q z (next i) = d := by
  have hq : Q z (next i) = Q z i := by
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : z s = 0
    · simp [hs]
    rw [q_next (supported hz hs) hi]
  have hh (σ : Fin 2) : Real.sqrt (1-d^2) * hop z σ i (next i) + d * Q z i = 1 := by
    refine Eq.trans ?_ hu
    rw [dotProduct]
    rw [pair_hop z σ (successor h4 hi), Q, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : z s = 0
    · simp [hs]
    have hv := supported hz hs
    rw [if_neg (hv i hi σ)]
    have he : Real.sqrt (1-d^2) * z (toggle σ (next i) (toggle σ i s)) =
        (1-d*q s i) * z s := by
      rw [hz, hz s, mul_left_comm, swap_amp hd h4 hv hi σ]
      ring
    rw [mul_left_comm, he]
    ring
  have he : Real.sqrt (1-d^2) * B z i + 2*d*Q z i = 2 := by
    rw [B, spin_sum]
    linarith only [hh 0,hh 1]
  have hb := local_bound hL z hu i
  rw [hq] at hb
  obtain ⟨h₁,h₂,h₃⟩ := equality_case _ _ _ _ _ (Real.sq_sqrt (sub_nonneg.mpr hd)) he hb
  exact ⟨h₁,h₂,h₃,hq.trans h₃⟩

lemma constant_mean (x : State L → ℝ) (i : Fin L) (v : ℝ)
    (h : ∀ j ∈ S i, B x j = v) : P x i = v := by
  have hn : ((S i).card : ℝ) ≠ 0 := by
    have hh : (S i).Nonempty := ⟨i, by simp [S]⟩
    exact_mod_cast hh.card_pos.ne'
  rw [P, Finset.sum_congr (s₂ := S i) rfl h, Finset.sum_const, nsmul_eq_mul]
  field_simp

lemma paired_witness (hL : 4 ≤ L) (h4 : L % 4 = 0) {d : ℝ} (h0 : d ≤ 0)
    (hd : d^2 ≤ 1) (c : ℝ) (hc : 0 < c) :
    let r := Real.sqrt (1-d^2)
    ∃ z : State L → ℝ, unitState z ∧ 4 * D z = L * d ∧
      A c z = L * c^2 + 2*c*(L*r) + 2*L*r^2 := by
  intro r
  obtain ⟨z,hu,b,hz⟩ := trial h4 h0
  have eq (i : Fin L) (hi : i ∈ pairs L) := attain hL h4 hd hu.1 hz hi
  have hn : (L : ℝ) = ((pairs L).card : ℝ) * 2 := by exact_mod_cast n_pairs h4
  refine ⟨z,hu,?_,?_⟩
  · rw [interaction, pair_sum h4]
    have e (i : Fin L) (hi : i ∈ pairs L) : Q z i + Q z (next i) = d+d := by
      rw [(eq i hi).2.2.1, (eq i hi).2.2.2]
    rw [Finset.sum_congr (s₂ := pairs L) rfl e, Finset.sum_const, nsmul_eq_mul, hn]
    ring
  have odd (j : Fin L) (hj : j.val % 2 ≠ 0) : B z j = 0 := by
    let i : Fin L := ⟨j.val - 1, by omega⟩
    have hi : i ∈ pairs L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i]; omega⟩
    have he : next i = j := Fin.ext ((successor h4 hi).trans (by dsimp [i]; omega))
    rw [← he]
    exact (eq i hi).2.1
  have e (i : Fin L) (hi : i ∈ pairs L) :
      max 0 (c+P z i)^2 + max 0 (c+P z (next i))^2 = (c+2*r)^2 + c^2 := by
    have h := (Finset.mem_filter.mp hi).2
    have hp : P z i = 2*r := by
      apply constant_mean
      intro j hj
      exact (eq j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hj).2).trans h⟩)).1
    have hpn : P z (next i) = 0 := by
      apply constant_mean
      intro j hj
      have ht := (Finset.mem_filter.mp hj).2
      have hh := successor h4 hi
      apply odd
      omega
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    rw [hp, hpn, add_zero, max_eq_right hc.le, max_eq_right (by positivity : 0 ≤ c+2*r)]
  rw [A, pair_sum h4, Finset.sum_congr (s₂ := pairs L) rfl e, Finset.sum_const, nsmul_eq_mul, hn]
  ring

lemma clipped_score (y : State L → ℝ) (c : ℝ) :
    (∑ i, max 0 (c+B y i)^2) ≤ L*c^2 + 2*c*(∑ i, B y i) + ∑ i, B y i^2 := by
  have h (i : Fin L) : max 0 (c+B y i)^2 ≤ c^2 + 2*c*B y i + B y i^2 := by
    rcases le_total 0 (c+B y i) with he | he
    · rw [max_eq_right he]
      exact le_of_eq (by ring)
    · rw [max_eq_left he]
      nlinarith only [sq_nonneg (c+B y i)]
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin] using he

theorem covered (hL : 4 ≤ L) (h4 : L % 4 = 0) (c : ℝ) (hc : 0 < c)
    (y : State L → ℝ) (hy : unitState y)
    (hregion : (∑ j, B y j) ≤ L * radius y ∨
      (∑ j, max 0 (c + B y j) ^ 2) ≤ L / 2 * ((c + 2 * radius y) ^ 2 + c ^ 2)) :
    comparison c y := by
  obtain ⟨hd,hb⟩ := strength hL y hy.1
  obtain ⟨z,hz,he,ha⟩ := paired_witness hL h4 (min_le_left _ _) hd c hc
  have hl : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hD : depth y * L ≤ 4 * D y := (le_div_iff₀ hl).mp (min_le_right _ _)
  refine ⟨z,z,hz,hz,1,zero_le_one,le_rfl,?_,?_⟩
  · change 4 * D z = L * depth y at he
    linarith only [hD,he]
  rw [one_mul, sub_self, zero_mul, add_zero, ha]
  change _ ≤ L * c^2 + 2*c*(L * radius y) + 2*L*radius y^2
  rcases hregion with hm | hm
  · apply le_trans (clipped_score y c)
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*c by positivity), hb]
  · exact hm.trans (le_of_eq (by ring))

end
end PairBound

theorem OMA.solution : OMA.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R1_H2_R1.H1 := by
  intro L hL h4 _ _ _ _ _ _ c hc _ y hy h
  exact PairBound.covered hL h4 c hc y hy h
