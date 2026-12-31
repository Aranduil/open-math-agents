import OMAReductions.R_counting_molecules_halting_versus_stable_R1
import Mathlib

-- Reduction counting-molecules-halting-versus-stable.R1.H2.R1 of step counting-molecules-halting-versus-stable.R1.H2
-- Credit: @doncan-orozco

/-!
Reduction of `counting-molecules-halting-versus-stable.R1.H2` (trimolecular networks without inflow)
to bimolecular networks.

Three-molecule reactions and inflow are not needed: `to_bimolecular`, proved here, turns every
network with `r` reactions, at most three reactants and at most three products, inflow allowed, into
a bimolecular network without inflow that has `9 r + 3` reactions and stably generates the same `x`.
Two of the three reactants bind reversibly; the reaction is certain only when the third one joins;
the output is counted by a separate species that changes only by the net effect of the reaction.

So the step follows from the bimolecular step `R1.H1` (`all_of_bimolecular`), and the two hypotheses
are, word for word, those of the reduction `R1.H1.R1`:
* `H1`, small stabilisation for bimolecular networks. This is the open part. It is sufficient for the
  step; it is not claimed to be necessary.
* `H2`, compilation of the bounded search into a halting network with `O(r)` reactions.
The lemmas up to `bimolecular_step` are those of `R1.H1.R1`.
-/

namespace OMA.R_counting_molecules_halting_versus_stable_R1_H2_R1

open OMA.S_counting_molecules_halting_versus_stable
open scoped BigOperators

/-- Small stabilisation: a bimolecular network with `r` reactions and no inflow that stably
generates `x` reaches some output-stable state along a path all of whose states have at most
`2 ^ 2 ^ (D * r)` molecules. This is the open part. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ (x : ℕ) (s : ℕ) (N : CRN s), 4 ≤ x → 1 ≤ N.reactions.length →
    (∀ ρ ∈ N.reactions, (∃ X, 0 < ρ.reac X) ∧ ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2) →
    N.StablyGenerates x →
    ∃ d : Fin s → ℕ,
      Relation.ReflTransGen
        (fun a b => N.Step a b ∧ ∑ X, b X ≤ 2 ^ 2 ^ (D * N.reactions.length)) N.start d ∧
      N.YFixed x d

/-- Compiling a bounded search: if `x` is the common value of `Y` in all states that are reachable
within `B = 2 ^ 2 ^ (D * r)` molecules and from which `Y` cannot change using at most `B` extra
molecules, and such a state exists, then `O(r)` reactions haltingly generate `x`. -/
def H2 : Prop :=
  ∀ D : ℕ, ∃ C : ℕ, ∀ (x : ℕ) (s : ℕ) (N : CRN s) (B : ℕ), 4 ≤ x → 1 ≤ N.reactions.length →
    (∀ ρ ∈ N.reactions, (∃ X, 0 < ρ.reac X) ∧ ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2) →
    B = 2 ^ 2 ^ (D * N.reactions.length) →
    (∃ d : Fin s → ℕ,
      Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ B) N.start d ∧
      ∀ e, Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ ∑ X, d X + B) d e →
        e N.Y = d N.Y) →
    (∀ d : Fin s → ℕ,
      Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ B) N.start d →
      (∀ e, Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ ∑ X, d X + B) d e →
        e N.Y = d N.Y) → d N.Y = x) →
    ∃ (s' : ℕ) (N' : CRN s'), N'.Small ∧ N'.HaltinglyGenerates x ∧
      N'.reactions.length ≤ C * N.reactions.length

/-! ### Small instability witnesses

Covering runs are written out below, since a reduction declares no helper definitions: for a set `I`
of tracked species, a run of `m` reactions from `a` covering `t` is a sequence of states `qq` that
starts at `a`, follows the reactions, and ends above `t`, all of it on the species of `I` only. -/

lemma cov_ext {s : ℕ} {l : List (Reaction s)} {I : Finset (Fin s)}
    {t a b : Fin s → ℕ} {m : ℕ} (hab : ∀ X ∈ I, a X = b X) (h :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z)) :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = b Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z) := by
  obtain ⟨q, h0, h1, h2⟩ := h
  exact ⟨q, fun X hX => (h0 X hX).trans (hab X hX), h1, h2⟩

lemma cov_cons {s : ℕ} {l : List (Reaction s)} {I : Finset (Fin s)}
    {t a : Fin s → ℕ} {m : ℕ} (ρ : Reaction s) (hρ : ρ ∈ l) (hle : ∀ X ∈ I, ρ.reac X ≤ a X)
    (h :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = (a - ρ.reac + ρ.prod) Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z)) :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < (m + 1), ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq (m + 1) Z) := by
  obtain ⟨q, h0, h1, h2⟩ := h
  refine ⟨fun j => Nat.casesOn j a q, fun X _ => rfl, ?_, fun X hX => h2 X hX⟩
  intro j hj
  cases j with
  | zero => exact ⟨ρ, hρ, fun X hX => ⟨hle X hX, by simpa using h0 X hX⟩⟩
  | succ j => exact h1 j (by omega)

lemma cov_uncons {s : ℕ} {l : List (Reaction s)} {I : Finset (Fin s)}
    {t a : Fin s → ℕ} {m : ℕ} (h :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < (m + 1), ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq (m + 1) Z)) :
    ∃ ρ ∈ l, (∀ X ∈ I, ρ.reac X ≤ a X) ∧ (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = (a - ρ.reac + ρ.prod) Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z) := by
  obtain ⟨q, h0, h1, h2⟩ := h
  obtain ⟨ρ, hρ, hs⟩ := h1 0 (by omega)
  refine ⟨ρ, hρ, fun X hX => by rw [← h0 X hX]; exact (hs X hX).1,
    fun j => q (j + 1), fun X hX => ?_, fun j hj => h1 (j + 1) (by omega), h2⟩
  have := (hs X hX).2
  rw [h0 X hX] at this
  simpa using this

lemma cov_mono {s : ℕ} {l : List (Reaction s)} {I J : Finset (Fin s)} (hJ : J ⊆ I)
    {t a : Fin s → ℕ} {m : ℕ} (h :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z)) :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ J, qq 0 Z = a Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ J, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ J, t Z ≤ qq m Z) := by
  obtain ⟨q, h0, h1, h2⟩ := h
  refine ⟨q, fun X hX => h0 X (hJ hX), fun j hj => ?_, fun X hX => h2 X (hJ hX)⟩
  obtain ⟨ρ, hρ, hs⟩ := h1 j hj
  exact ⟨ρ, hρ, fun X hX => hs X (hJ hX)⟩

/-- Replace the part of a run after step `p` by another covering run. -/
lemma cov_splice {s : ℕ} {l : List (Reaction s)} {I : Finset (Fin s)}
    {t : Fin s → ℕ} {m : ℕ} : ∀ (p : ℕ) (q : ℕ → Fin s → ℕ),
    (∀ j < p, ∃ ρ ∈ l, ∀ X ∈ I, ρ.reac X ≤ q j X ∧
      q (j + 1) X = q j X - ρ.reac X + ρ.prod X) →
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = (q p) Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z) →
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = (q 0) Z) ∧
      (∀ i < (m + p), ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq (m + p) Z) := by
  intro p
  induction p with
  | zero => intro q _ h; exact h
  | succ p ih =>
    intro q hq h
    obtain ⟨ρ, hρ, hs⟩ := hq 0 (by omega)
    have h' := ih (fun j => q (j + 1)) (fun j hj => hq (j + 1) (by omega)) h
    refine cov_cons ρ hρ (fun X hX => (hs X hX).1) (cov_ext (fun X hX => ?_) h')
    simpa using (hs X hX).2

/-- Species that start high enough need not be tracked. -/
lemma cov_lift {s : ℕ} {l : List (Reaction s)} {t : Fin s → ℕ}
    (hl : ∀ ρ ∈ l, ∀ X, ρ.reac X ≤ 2) (ht : ∀ X, t X ≤ 2) {I J : Finset (Fin s)} :
    ∀ (m : ℕ) (a : Fin s → ℕ), (∀ X ∈ I, X ∉ J → 2 * m + 2 ≤ a X) →
      (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ J, qq 0 Z = a Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ J, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ J, t Z ≤ qq m Z) →
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z) := by
  intro m
  induction m with
  | zero =>
    rintro a hhi ⟨q, h0, _, h2⟩
    refine ⟨fun _ => a, fun X _ => rfl, fun j hj => by omega, fun X hX => ?_⟩
    by_cases hXJ : X ∈ J
    · show t X ≤ a X
      rw [← h0 X hXJ]; exact h2 X hXJ
    · have := hhi X hX hXJ
      have := ht X
      show t X ≤ a X
      omega
  | succ m ih =>
    intro a hhi h
    obtain ⟨ρ, hρ, hle, h'⟩ := cov_uncons h
    refine cov_cons ρ hρ (fun X hX => ?_) (ih _ (fun X hX hXJ => ?_) h')
    · by_cases hXJ : X ∈ J
      · exact hle X hXJ
      · have := hhi X hX hXJ
        have := hl ρ hρ X
        omega
    · have := hhi X hX hXJ
      have := hl ρ hρ X
      simp only [Pi.add_apply, Pi.sub_apply]
      omega

lemma thin_inj {s : ℕ} {M : ℕ → ℕ} {I : Finset (Fin s)}
    {a : Fin s → ℕ} (h : (∀ i < I.card, i + 1 ≤ (I.filter (fun Z => a Z < M i)).card)) :
    ∃ f : Fin I.card → I, Function.Bijective f ∧ ∀ k, a (f k) < M k := by
  classical
  let u : Fin I.card → Finset I := fun k => Finset.univ.filter (fun X : I => a X < M k)
  have hu : ∀ k : Fin I.card, (k : ℕ) + 1 ≤ (u k).card := by
    intro k
    refine (h k k.2).trans (le_of_eq ?_)
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext X
    simp [u, and_comm]
  have hall : ∀ S : Finset (Fin I.card), S.card ≤ (S.biUnion u).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    · let k := S.max' hS
      have h1 : S.card ≤ (k : ℕ) + 1 := by
        have hsub : S ⊆ Finset.Iic k := fun j hj => Finset.mem_Iic.2 (S.le_max' j hj)
        simpa using Finset.card_le_card hsub
      exact h1.trans ((hu k).trans (Finset.card_le_card
        (Finset.subset_biUnion_of_mem u (S.max'_mem hS))))
  obtain ⟨f, hf, hfu⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective u).1 hall
  refine ⟨f, ?_, fun k => by simpa [u] using hfu k⟩
  exact (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩

/-- There are at most `i ^ i * ∏ M k` thin states up to agreement on `I`. -/
lemma thin_pigeon {s : ℕ} {M : ℕ → ℕ} {I : Finset (Fin s)}
    (q : ℕ → Fin s → ℕ)
    (h : ∀ j ≤ I.card ^ I.card * ∏ k : Fin I.card, M k, (∀ i < I.card, i + 1 ≤ (I.filter (fun Z => (q j) Z < M i)).card)) :
    ∃ p p', p < p' ∧ p' ≤ I.card ^ I.card * ∏ k : Fin I.card, M k ∧
      ∀ X ∈ I, q p X = q p' X := by
  classical
  set K := I.card ^ I.card * ∏ k : Fin I.card, M k with hK
  choose f hf hlt using fun j : Fin (K + 1) => thin_inj (h j (by omega))
  let g : Fin (K + 1) → (Fin I.card → I) × ((k : Fin I.card) → Fin (M k)) :=
    fun j => (f j, fun k => ⟨q j (f j k), hlt j k⟩)
  have hcard : Fintype.card ((Fin I.card → I) × ((k : Fin I.card) → Fin (M k))) <
      Fintype.card (Fin (K + 1)) := by
    simp [hK, Fintype.card_pi]
  obtain ⟨p, p', hne, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have key : ∀ X ∈ I, q p X = q p' X := by
    intro X hX
    obtain ⟨k, hk⟩ := (hf p).2 ⟨X, hX⟩
    have h1 : f p = f p' := congrArg Prod.fst hg
    have h2 := congrArg Fin.val (congrFun (congrArg Prod.snd hg) k)
    have h3 : q p (f p k) = q p' (f p' k) := h2
    rw [← h1, hk] at h3
    exact h3
  rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e) : (p : ℕ) ≠ p') with hlt' | hlt'
  · exact ⟨p, p', hlt', by omega, key⟩
  · exact ⟨p', p, hlt', by omega, fun X hX => (key X hX).symm⟩

lemma bound_step (n : ℕ) :
    (n + 1) ^ (n + 1) * ∏ k ∈ Finset.range (n + 1), (2 * 2 ^ 4 ^ k + 2) + 2 ^ 4 ^ n
      ≤ 2 ^ 4 ^ (n + 1) := by
  have hsum : ∀ n : ℕ, 3 * ∑ k ∈ Finset.range (n + 1), 4 ^ k + 1 = 4 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, pow_succ 4 (n + 1)]; omega
  have hprod : ∏ k ∈ Finset.range (n + 1), (2 * 2 ^ 4 ^ k + 2)
      ≤ 2 ^ (∑ k ∈ Finset.range (n + 1), 4 ^ k + 2 * (n + 1)) := by
    calc ∏ k ∈ Finset.range (n + 1), (2 * 2 ^ 4 ^ k + 2)
        ≤ ∏ k ∈ Finset.range (n + 1), 2 ^ (4 ^ k + 2) := by
          refine Finset.prod_le_prod' fun k _ => ?_
          have : 1 ≤ 2 ^ 4 ^ k := Nat.one_le_two_pow
          rw [pow_add]; omega
      _ = _ := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
          simp [mul_comm]
  have hn : (n + 1) ^ (n + 1) ≤ 2 ^ (n * (n + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)) _
  have hq : ∀ n : ℕ, 3 * n ^ 2 + 9 * n + 9 ≤ 2 * 4 ^ (n + 1) + 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ 4 (n + 1)]; nlinarith
  have hS := hsum n
  have hQ := hq n
  set S := ∑ k ∈ Finset.range (n + 1), 4 ^ k with hSdef
  have hexp : n * (n + 1) + (S + 2 * (n + 1)) + 1 ≤ 4 ^ (n + 1) := by nlinarith
  have hnS : 4 ^ n ≤ n * (n + 1) + (S + 2 * (n + 1)) := by
    have : 4 ^ n ≤ S := Finset.single_le_sum (f := fun k => 4 ^ k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_self n))
    omega
  calc _ ≤ 2 ^ (n * (n + 1)) * 2 ^ (S + 2 * (n + 1)) + 2 ^ 4 ^ n :=
        Nat.add_le_add_right (Nat.mul_le_mul hn hprod) _
    _ ≤ 2 ^ (n * (n + 1) + (S + 2 * (n + 1))) + 2 ^ (n * (n + 1) + (S + 2 * (n + 1))) := by
        rw [← pow_add]
        exact Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) hnS) _
    _ = 2 ^ (n * (n + 1) + (S + 2 * (n + 1)) + 1) := by rw [pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hexp

/-- Coverability has witnesses of length `2 ^ 4 ^ i`, where `i` is the number of tracked species,
whatever the first state is. -/
lemma cov_short {s : ℕ} {l : List (Reaction s)} {t : Fin s → ℕ}
    (hl : ∀ ρ ∈ l, ∀ X, ρ.reac X ≤ 2) (ht : ∀ X, t X ≤ 2) :
    ∀ (i : ℕ) (I : Finset (Fin s)), I.card = i → ∀ (a : Fin s → ℕ) (m : ℕ), (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z) →
      ∃ m' ≤ 2 ^ 4 ^ i, (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m', ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m' Z) := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro I hI a m hm
    cases i with
    | zero =>
      have hI0 : I = ∅ := Finset.card_eq_zero.1 hI
      subst hI0
      exact ⟨0, Nat.zero_le _, fun _ => a, by simp, by simp, by simp⟩
    | succ n =>
      let M : ℕ → ℕ := fun k => 2 * 2 ^ 4 ^ k + 2
      have hLm : ∀ {k k' : ℕ}, k ≤ k' → 2 ^ 4 ^ k ≤ 2 ^ 4 ^ k' := fun h =>
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
      let K := I.card ^ I.card * ∏ k : Fin I.card, M k
      have hKb : K + 2 ^ 4 ^ n ≤ 2 ^ 4 ^ (n + 1) := by
        have h1 := bound_step n
        have h2 : K = (n + 1) ^ (n + 1) * ∏ k ∈ Finset.range (n + 1), (2 * 2 ^ 4 ^ k + 2) := by
          simp only [K]
          rw [Fin.prod_univ_eq_prod_range M I.card, hI]
        rw [h2]; exact h1
      have hex : ∃ m, (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z) := ⟨m, hm⟩
      let m₀ := Nat.find hex
      have hm₀ :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m₀, ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m₀ Z) := Nat.find_spec hex
      have hmin : ∀ m', (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < m', ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m' Z) → m₀ ≤ m' := fun m' h => Nat.find_min' hex h
      refine ⟨m₀, ?_, hm₀⟩
      by_contra hbig
      have hbig' : K + 2 ^ 4 ^ n < m₀ := by omega
      have hKm : K < m₀ := lt_of_le_of_lt (Nat.le_add_right _ _) hbig'
      obtain ⟨q, h0, h1, h2⟩ := hm₀
      have hsuf : ∀ p ≤ m₀, (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = (q p) Z) ∧
      (∀ i < (m₀ - p), ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq (m₀ - p) Z) := fun p hp =>
        ⟨fun j => q (p + j), fun X _ => rfl, fun j hj => h1 (p + j) (by omega), by
          have : p + (m₀ - p) = m₀ := by omega
          simpa [this] using h2⟩
      have hpre : ∀ p ≤ m₀, ∀ m', (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = (q p) Z) ∧
      (∀ i < m', ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m' Z) →
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = a Z) ∧
      (∀ i < (m' + p), ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq (m' + p) Z) := fun p hp m' h =>
        cov_ext h0 (cov_splice p q (fun j hj => h1 j (by omega)) h)
      by_cases hthin : ∀ j ≤ K, (∀ i < I.card, i + 1 ≤ (I.filter (fun Z => (q j) Z < M i)).card)
      · obtain ⟨p, p', hpp, hp', heq⟩ := thin_pigeon q hthin
        have hp'' : p' ≤ K := hp'
        have hc := hpre p (by omega) _
          (cov_ext (fun X hX => (heq X hX).symm) (hsuf p' (by omega)))
        have := hmin _ hc
        omega
      · push Not at hthin
        obtain ⟨p, hp, hnt⟩ := hthin
        obtain ⟨k, hk, hc⟩ := hnt
        set J := I.filter (fun X => q p X < M k) with hJ
        obtain ⟨m', hm', hcov⟩ := ih J.card (by omega) J rfl (q p) (m₀ - p)
          (cov_mono (Finset.filter_subset _ _) (hsuf p (by omega)))
        have hm'k : m' ≤ 2 ^ 4 ^ k := hm'.trans (hLm (by omega))
        have hkn : 2 ^ 4 ^ k ≤ 2 ^ 4 ^ n := hLm (by omega)
        have hcI :
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = (q p) Z) ∧
      (∀ i < m', ∃ τ ∈ l, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m' Z) := by
          refine cov_lift hl ht m' (q p) (fun X hX hXJ => ?_) hcov
          have : M k ≤ q p X := by
            by_contra hlt
            exact hXJ (Finset.mem_filter.2 ⟨hX, by omega⟩)
          simp only [M] at this
          omega
        have := hmin _ (hpre p (by omega) _ hcI)
        omega

/-- At most `2 r` species occur as reactants. -/
lemma card_reactants {s : ℕ} (l : List (Reaction s)) (h : ∀ ρ ∈ l, ∑ X, ρ.reac X ≤ 2) :
    ∃ R : Finset (Fin s), R.card ≤ 2 * l.length ∧ ∀ ρ ∈ l, ∀ X, X ∉ R → ρ.reac X = 0 := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons ρ l ih =>
    obtain ⟨R, hR, h0⟩ := ih fun τ hτ => h τ (List.mem_cons_of_mem _ hτ)
    let U := Finset.univ.filter (fun X => ρ.reac X ≠ 0)
    have hU : U.card ≤ 2 := by
      refine le_trans ?_ (h ρ List.mem_cons_self)
      rw [Finset.card_eq_sum_ones]
      calc ∑ X ∈ U, 1 ≤ ∑ X ∈ U, ρ.reac X := Finset.sum_le_sum fun X hX =>
            Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hX).2
        _ ≤ ∑ X, ρ.reac X := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    refine ⟨U ∪ R, ?_, ?_⟩
    · have := Finset.card_union_le U R
      simp only [List.length_cons]; omega
    · intro τ hτ X hX
      simp only [Finset.mem_union, not_or] at hX
      rcases List.mem_cons.1 hτ with rfl | hτ
      · by_contra hne
        exact hX.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      · exact h0 τ hτ X hX.2

lemma step_total {s : ℕ} (ρ : Reaction s) (h1 : ∃ X, 0 < ρ.reac X)
    (h2 : ∑ X, ρ.prod X ≤ 2) (a : Fin s → ℕ) (hle : ρ.reac ≤ a) :
    ∑ X, (a - ρ.reac + ρ.prod) X ≤ ∑ X, a X + 1 := by
  obtain ⟨X₀, hX₀⟩ := h1
  have h3 : 1 ≤ ∑ X, ρ.reac X :=
    le_trans hX₀ (Finset.single_le_sum (f := ρ.reac) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ X₀))
  have h4 : ∑ X, (a - ρ.reac) X + ∑ X, ρ.reac X = ∑ X, a X := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun X _ => Nat.sub_add_cancel (hle X)
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  omega

lemma cov_of_reach {s : ℕ} (N : CRN s) {c e t : Fin s → ℕ} (h : N.Reach c e)
    (ht : t ≤ e) (I : Finset (Fin s)) : ∃ m, (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ I, qq 0 Z = c Z) ∧
      (∀ i < m, ∃ τ ∈ N.reactions, ∀ Z ∈ I, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ I, t Z ≤ qq m Z) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => e, fun X _ => rfl, fun j hj => by omega, fun X _ => ht X⟩
  | head hs _ ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨ρ, hρ, hle, rfl⟩ := hs
    exact ⟨m + 1, cov_cons ρ hρ (fun X _ => hle X) hm⟩

/-- A run on the reactant species is a run of the network. -/
lemma reach_of_cov {s : ℕ} (N : CRN s)
    (hbi : ∀ ρ ∈ N.reactions, (∃ X, 0 < ρ.reac X) ∧ ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2)
    (R : Finset (Fin s)) (hR : ∀ ρ ∈ N.reactions, ∀ X, X ∉ R → ρ.reac X = 0)
    {t : Fin s → ℕ} (htR : ∀ X, X ∉ R → t X = 0) (B : ℕ) :
    ∀ (m : ℕ) (c : Fin s → ℕ), ∑ X, c X + m ≤ B →
    (∃ qq : ℕ → Fin s → ℕ, (∀ Z ∈ R, qq 0 Z = c Z) ∧
      (∀ i < m, ∃ τ ∈ N.reactions, ∀ Z ∈ R, τ.reac Z ≤ qq i Z ∧
        qq (i + 1) Z = qq i Z - τ.reac Z + τ.prod Z) ∧ ∀ Z ∈ R, t Z ≤ qq m Z) →
      ∃ e, Relation.ReflTransGen (fun a b => N.Step a b ∧ ∑ X, b X ≤ B) c e ∧ t ≤ e ∧
        ∑ X, e X ≤ ∑ X, c X + m := by
  intro m
  induction m with
  | zero =>
    rintro c _ ⟨q, h0, _, h2⟩
    refine ⟨c, Relation.ReflTransGen.refl, fun X => ?_, le_rfl⟩
    by_cases hX : X ∈ R
    · rw [← h0 X hX]; exact h2 X hX
    · rw [htR X hX]; exact Nat.zero_le _
  | succ m ih =>
    intro c hB h
    obtain ⟨ρ, hρ, hle, h'⟩ := cov_uncons h
    have hle' : ρ.reac ≤ c := fun X => by
      by_cases hX : X ∈ R
      · exact hle X hX
      · rw [hR ρ hρ X hX]; exact Nat.zero_le _
    have htot := step_total ρ (hbi ρ hρ).1 (hbi ρ hρ).2.2 c hle'
    obtain ⟨e, he, hte, hsum⟩ := ih _ (by omega) h'
    exact ⟨e, Relation.ReflTransGen.head ⟨⟨ρ, hρ, hle', rfl⟩, by omega⟩ he, hte, by omega⟩

/-- If `Y` can change from `c`, some reachable state enables a reaction with a net effect on `Y`. -/
lemma changer_of_not_fixed {s : ℕ} (N : CRN s) {c e : Fin s → ℕ} (h : N.Reach c e)
    (hne : e N.Y ≠ c N.Y) :
    ∃ b, N.Reach c b ∧ ∃ ρ ∈ N.reactions, ρ.reac ≤ b ∧ ρ.reac N.Y ≠ ρ.prod N.Y := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail b d hb hs ih =>
    by_cases hbY : b N.Y = c N.Y
    · obtain ⟨ρ, hρ, hle, rfl⟩ := hs
      refine ⟨b, hb, ρ, hρ, hle, fun heq => hne ?_⟩
      have : ρ.reac N.Y ≤ b N.Y := hle N.Y
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    · exact ih hbY

/-- Small instability witnesses: if the count of `Y` can still change from `c`, then it can be
changed along a path that never has more than `2 ^ 2 ^ (5 * r)` molecules above the total of `c`.
The linear exponent follows the thin-configuration argument of Künnemann, Mazowiecki, Schütze,
Sinclair-Banks and Węgrzycki (2023), which sharpens Rackoff's bound (1978). -/
lemma small_witness {s : ℕ} (N : CRN s) (c : Fin s → ℕ) (hr : 1 ≤ N.reactions.length)
    (hbi : ∀ ρ ∈ N.reactions, (∃ X, 0 < ρ.reac X) ∧ ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2)
    (hn : ¬ N.YFixed (c N.Y) c) :
    ∃ e : Fin s → ℕ,
      Relation.ReflTransGen
        (fun a b => N.Step a b ∧
          ∑ X, b X ≤ ∑ X, c X + 2 ^ 2 ^ (5 * N.reactions.length)) c e ∧
      e N.Y ≠ c N.Y := by
  unfold CRN.YFixed at hn
  push Not at hn
  obtain ⟨e, he, hne⟩ := hn
  obtain ⟨b, hb, ρ, hρ, hle, hY⟩ := changer_of_not_fixed N he hne
  obtain ⟨R, hRc, hR⟩ := card_reactants N.reactions fun ρ hρ => (hbi ρ hρ).2.1
  have hl : ∀ ρ ∈ N.reactions, ∀ X, ρ.reac X ≤ 2 := fun ρ hρ X =>
    le_trans (Finset.single_le_sum (f := ρ.reac) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ X)) (hbi ρ hρ).2.1
  obtain ⟨m, hm⟩ := cov_of_reach N hb hle R
  obtain ⟨m', hm', hcov⟩ := cov_short hl (hl ρ hρ) R.card R rfl c m hm
  have hbound : m' + 1 ≤ 2 ^ 2 ^ (5 * N.reactions.length) := by
    have h1 : 4 ^ R.card ≤ 2 ^ (4 * N.reactions.length) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (4 * N.reactions.length) < 2 ^ (5 * N.reactions.length) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ 4 ^ R.card < 2 ^ 2 ^ (5 * N.reactions.length) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨d, hd, htd, hsum⟩ := reach_of_cov N hbi R hR (hR ρ hρ)
    (∑ X, c X + 2 ^ 2 ^ (5 * N.reactions.length)) m' c (by omega) hcov
  by_cases hdY : d N.Y = c N.Y
  · refine ⟨d - ρ.reac + ρ.prod, hd.tail ⟨⟨ρ, hρ, htd, rfl⟩, ?_⟩, ?_⟩
    · have := step_total ρ (hbi ρ hρ).1 (hbi ρ hρ).2.2 d htd
      omega
    · have : ρ.reac N.Y ≤ d N.Y := htd N.Y
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
  · exact ⟨d, hd, hdY⟩

/-- Reachability is monotone in the step relation. -/
lemma rtg_weaken {α : Type} {p q : α → α → Prop} (h : ∀ a b, p a b → q a b) {a b : α}
    (hab : Relation.ReflTransGen p a b) : Relation.ReflTransGen q a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (h _ _ hs)

/-- The bimolecular step, as in the reduction `R1.H1.R1`. -/
lemma bimolecular_step : H1 → H2 → OMA.R_counting_molecules_halting_versus_stable_R1.H1 := by
  rintro ⟨D1, h1⟩ h3
  obtain ⟨C, hC⟩ := h3 (max D1 5)
  refine ⟨C, fun x s N hx hr hbi hst => ?_⟩
  have hB1 : 2 ^ 2 ^ (D1 * N.reactions.length) ≤ 2 ^ 2 ^ (max D1 5 * N.reactions.length) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right _ (le_max_left _ _)))
  have hB2 : 2 ^ 2 ^ (5 * N.reactions.length) ≤ 2 ^ 2 ^ (max D1 5 * N.reactions.length) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right _ (le_max_right _ _)))
  refine hC x s N _ hx hr hbi rfl ?_ ?_
  · obtain ⟨d, hd, hfix⟩ := h1 x s N hx hr hbi hst
    refine ⟨d, rtg_weaken (fun a b h => ⟨h.1, h.2.trans hB1⟩) hd, fun e he => ?_⟩
    have h0 : N.Reach d e := rtg_weaken (fun a b h => h.1) he
    rw [hfix e h0, hfix d Relation.ReflTransGen.refl]
  · intro d hd hloc
    have hreach : N.Reach N.start d := rtg_weaken (fun a b h => h.1) hd
    have hfix : N.YFixed (d N.Y) d := by
      by_contra hn
      obtain ⟨e, he, hne⟩ := small_witness N d hr hbi hn
      exact hne (hloc e (rtg_weaken
        (fun a b h => ⟨h.1, h.2.trans (Nat.add_le_add_left hB2 _)⟩) he))
    obtain ⟨e, he, hx'⟩ := hst d hreach
    rw [← hfix e he, hx' e Relation.ReflTransGen.refl]

/-! ### Bimolecular networks simulate all small networks -/

lemma count_weight {n : ℕ} (w : Fin n → ℕ) (u : List (Fin n)) :
    ∑ z, u.count z * w z = (u.map w).sum := by
  induction u with
  | nil => simp
  | cons b u ih =>
    simp only [List.count_cons, add_mul, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    simp [add_comm]

/-- A linear functional changes along a reaction by its value on the products minus reactants. -/
lemma weight_step {n : ℕ} (w c : Fin n → ℕ) (u v : List (Fin n)) (h : ∀ z, u.count z ≤ c z) :
    ∑ z, (c z - u.count z + v.count z) * w z + (u.map w).sum =
      ∑ z, c z * w z + (v.map w).sum := by
  rw [← count_weight w u, ← count_weight w v, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have := h z
  rw [← add_mul, ← add_mul]
  congr 1
  omega

lemma weight_ge {n : ℕ} (w c : Fin n → ℕ) (z : Fin n) : c z * w z ≤ ∑ z, c z * w z :=
  Finset.single_le_sum (f := fun z => c z * w z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)

lemma weight_le {n : ℕ} (w c : Fin n → ℕ) (u : List (Fin n)) (h : ∀ z, u.count z ≤ c z) :
    (u.map w).sum ≤ ∑ z, c z * w z := by
  rw [← count_weight w u]
  exact Finset.sum_le_sum fun z _ => Nat.mul_le_mul_right _ (h z)

lemma single_le {n : ℕ} {c : Fin n → ℕ} {p : Fin n} (h : 0 < c p) : ∀ z, [p].count z ≤ c z := by
  intro z
  by_cases hz : p = z
  · subst hz; simp; omega
  · simp [hz]

lemma pair_le {n : ℕ} {c : Fin n → ℕ} {p q : Fin n} (hpq : p ≠ q) (h : 0 < c p) (h' : 0 < c q) :
    ∀ z, [p, q].count z ≤ c z := by
  intro z
  by_cases hz : p = z
  · subst hz; simp [List.count_cons, hpq.symm]; omega
  · by_cases hy : q = z
    · subst hy; simp [List.count_cons, hpq]; omega
    · simp [hz, hy]

/-- A count vector of total at most `n` is written as a list of `n` species or blanks. -/
lemma pad_list {s : ℕ} : ∀ (n : ℕ) (f : Fin s → ℕ), ∑ X, f X ≤ n →
    ∃ l : List (Option (Fin s)), l.length = n ∧ ∀ X, l.count (some X) = f X := by
  intro n
  induction n with
  | zero =>
    intro f hf
    refine ⟨[], rfl, fun X => ?_⟩
    have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ X)
    simp; omega
  | succ n ih =>
    intro f hf
    by_cases h0 : ∃ X, 0 < f X
    · obtain ⟨X, hX⟩ := h0
      obtain ⟨l, hl, hc⟩ := ih (fun Z => f Z - if Z = X then 1 else 0) (by
        have h1 : ∑ Z, (f Z - if Z = X then 1 else 0) + ∑ Z, (if Z = X then 1 else 0) = ∑ Z, f Z := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun Z _ => ?_
          split_ifs with h
          · subst h; omega
          · omega
        simp at h1 ⊢
        omega)
      refine ⟨some X :: l, by simp [hl], fun Z => ?_⟩
      rw [List.count_cons, hc]
      by_cases h : Z = X
      · subst h; simp; omega
      · have : X ≠ Z := fun e => h e.symm
        simp [h, this]
    · push Not at h0
      refine ⟨List.replicate (n + 1) none, by simp, fun X => ?_⟩
      have := h0 X
      rw [List.count_replicate]; simp; omega

set_option maxHeartbeats 4000000 in
/-- The network that carries out three-molecule reactions with two-molecule ones is faithful. The
species of the new network are `a (some X)` (the old species `X`), the filler `a none`, the output
`V`, a catalyst `K`, two leader stages `L0`, `L1`, and for the reaction `i` a complex `B i` and the
stages `D0 i, …, D5 i` that follow once the reaction is certain to happen. -/
lemma sim_core {s r n : ℕ} (N : CRN s) (N' : CRN n) (x : ℕ)
    (R P : Fin r → Fin s → ℕ) (A1 A2 A3 P1 P2 P3 : Fin r → Option (Fin s))
    (hN : ∀ c d, N.Step c d ↔ ∃ i, R i ≤ c ∧ d = c - R i + P i)
    (hR : ∀ i X, R i X = (if A1 i = some X then 1 else 0) + (if A2 i = some X then 1 else 0) +
      (if A3 i = some X then 1 else 0))
    (hP : ∀ i X, P i X = (if P1 i = some X then 1 else 0) + (if P2 i = some X then 1 else 0) +
      (if P3 i = some X then 1 else 0))
    (a : Option (Fin s) → Fin n) (V K L0 L1 : Fin n) (B D0 D1 D2 D3 D4 D5 : Fin r → Fin n)
    (hw : ∀ (f : Option (Fin s) → ℕ) (v k l0 l1 : ℕ) (b d0 d1 d2 d3 d4 d5 : Fin r → ℕ),
      ∃ w : Fin n → ℕ, (∀ o, w (a o) = f o) ∧ w V = v ∧ w K = k ∧ w L0 = l0 ∧ w L1 = l1 ∧
        (∀ i, w (B i) = b i) ∧ (∀ i, w (D0 i) = d0 i) ∧ (∀ i, w (D1 i) = d1 i) ∧
        (∀ i, w (D2 i) = d2 i) ∧ (∀ i, w (D3 i) = d3 i) ∧ (∀ i, w (D4 i) = d4 i) ∧
        (∀ i, w (D5 i) = d5 i))
    (hc : ∀ z, (∃ o, z = a o) ∨ z = V ∨ z = K ∨ z = L0 ∨ z = L1 ∨ (∃ i, z = B i) ∨
      (∃ i, z = D0 i) ∨ (∃ i, z = D1 i) ∨ (∃ i, z = D2 i) ∨ (∃ i, z = D3 i) ∨ (∃ i, z = D4 i) ∨
      (∃ i, z = D5 i))
    (T : List (Fin n) → List (Fin n) → Prop)
    (hT : ∀ u v, T u v ↔ (u = [L0] ∧ v = [K, L1]) ∨
      (u = [L1] ∧ v = [a (some N.leader), if N.leader = N.Y then V else a none]) ∨
      (u = [K] ∧ v = [K, a none]) ∨
      ∃ i, (u = [a (A1 i), a (A2 i)] ∧ v = [B i]) ∨ (u = [B i] ∧ v = [a (A1 i), a (A2 i)]) ∨
        (u = [B i, a (A3 i)] ∧ v = [D0 i]) ∨
        (u = [D0 i, a none] ∧ v = [D1 i, if R i N.Y + 1 ≤ P i N.Y then V else a none]) ∨
        (u = [D1 i, a none] ∧ v = [D2 i, if R i N.Y + 2 ≤ P i N.Y then V else a none]) ∨
        (u = [D2 i, a none] ∧ v = [D3 i, if R i N.Y + 3 ≤ P i N.Y then V else a none]) ∨
        (u = [D3 i, if P i N.Y + 1 ≤ R i N.Y then V else a none] ∧ v = [D4 i, a (P1 i)]) ∨
        (u = [D4 i, if P i N.Y + 2 ≤ R i N.Y then V else a none] ∧ v = [D5 i, a (P2 i)]) ∨
        (u = [D5 i, if P i N.Y + 3 ≤ R i N.Y then V else a none] ∧ v = [a (P3 i)]))
    (hS : ∀ c d, N'.Step c d ↔ ∃ u v, T u v ∧ (∀ z, u.count z ≤ c z) ∧
      d = fun z => c z - u.count z + v.count z)
    (hlead : N'.leader = L0) (hYV : N'.Y = V) (hst : N.StablyGenerates x) :
    N'.StablyGenerates x := by
  -- the weights: decoded state, output balance, catalyst, unfinished work
  choose wd da dV dK d0 d1 dB dD0 dD1 dD2 dD3 dD4 dD5 using fun X : Fin s => hw (fun o => if o = some X then 1 else 0) 0 0
    (if N.leader = X then 1 else 0) (if N.leader = X then 1 else 0)
    (fun i => (if A1 i = some X then 1 else 0) + (if A2 i = some X then 1 else 0))
    (fun i => P i X) (fun i => P i X) (fun i => P i X) (fun i => P i X)
    (fun i => (if P2 i = some X then 1 else 0) + (if P3 i = some X then 1 else 0))
    (fun i => if P3 i = some X then 1 else 0)
  obtain ⟨wv, va, vV, vK, v0, v1, vB, vD0, vD1, vD2, vD3, vD4, vD5⟩ := hw (fun o => if o = some N.Y then 1 else 0) 0 0 0 0
    (fun i => (if A1 i = some N.Y then 1 else 0) + (if A2 i = some N.Y then 1 else 0))
    (fun i => R i N.Y) (fun i => R i N.Y + if R i N.Y + 1 ≤ P i N.Y then 1 else 0)
    (fun i => R i N.Y + (if R i N.Y + 1 ≤ P i N.Y then 1 else 0) +
      if R i N.Y + 2 ≤ P i N.Y then 1 else 0)
    (fun i => max (R i N.Y) (P i N.Y))
    (fun i => (if P2 i = some N.Y then 1 else 0) + (if P3 i = some N.Y then 1 else 0) +
      (if P i N.Y + 2 ≤ R i N.Y then 1 else 0) + if P i N.Y + 3 ≤ R i N.Y then 1 else 0)
    (fun i => (if P3 i = some N.Y then 1 else 0) + if P i N.Y + 3 ≤ R i N.Y then 1 else 0)
  obtain ⟨wV, Va, VV, VK, V0, V1, VB, VD0, VD1, VD2, VD3, VD4, VD5⟩ := hw (fun _ => 0) 1 0 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
  obtain ⟨wk, ka, kV, kK, k0, k1, kB, kD0, kD1, kD2, kD3, kD4, kD5⟩ := hw (fun _ => 0) 0 1 1 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
  obtain ⟨wm, ma, mV, mK, m0, m1, mB, mD0, mD1, mD2, mD3, mD4, mD5⟩ := hw (fun _ => 0) 0 0 2 1 (fun _ => 1) (fun _ => 6) (fun _ => 5) (fun _ => 4)
    (fun _ => 3) (fun _ => 2) (fun _ => 1)
  choose wt ta tV tK t0 t1 tB tD0 tD1 tD2 tD3 tD4 tD5 using fun j : Fin r => hw (fun _ => 0) 0 0 0 0
    (fun _ => 0) (fun i => if i = j then 1 else 0) (fun i => if i = j then 1 else 0)
    (fun i => if i = j then 1 else 0) (fun i => if i = j then 1 else 0)
    (fun i => if i = j then 1 else 0) (fun i => if i = j then 1 else 0)
  obtain ⟨wl, la, lV, lK, l0, l1, lB, lD0, lD1, lD2, lD3, lD4, lD5⟩ := hw (fun _ => 0) 0 0 1 1
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  let dec : (Fin n → ℕ) → Fin s → ℕ := fun c X => ∑ z, c z * wd X z
  let ms : (Fin n → ℕ) → ℕ := fun c => ∑ z, c z * wm z
  let Inv : (Fin n → ℕ) → Prop := fun c =>
    ∑ z, c z * wV z = ∑ z, c z * wv z ∧ ∑ z, c z * wk z = 1
  have hVsum : ∀ c : Fin n → ℕ, ∑ z, c z * wV z = c V := by
    intro c
    rw [Finset.sum_eq_single V]
    · rw [VV, mul_one]
    · intro z _ hz
      have : wV z = 0 := by
        rcases hc z with ⟨o, rfl⟩ | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
          ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> first | exact absurd rfl hz | simp only [Va, VK, V0, V1, VB, VD0, VD1, VD2, VD3, VD4, VD5]
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- every step keeps the invariant; it keeps the decoded state unless reaction `i` is committed
  have hinv : ∀ c d, Inv c → N'.Step c d → Inv d := by
    rintro c d ⟨h1, h2⟩ hs
    obtain ⟨u, v, ht, hle, rfl⟩ := (hS c d).1 hs
    have s1 := weight_step wV c u v hle
    have s2 := weight_step wv c u v hle
    have s3 := weight_step wk c u v hle
    show ∑ z, (c z - u.count z + v.count z) * wV z = ∑ z, (c z - u.count z + v.count z) * wv z ∧
      ∑ z, (c z - u.count z + v.count z) * wk z = 1
    have key : (u.map wV).sum + (v.map wv).sum = (v.map wV).sum + (u.map wv).sum ∧
        (u.map wk).sum = (v.map wk).sum := by
      have na : wv (a none) = 0 := by rw [va]; simp
      have hifV : ∀ (p : Prop) [Decidable p],
          wV (if p then V else a none) = if p then 1 else 0 := by
        intro p _
        by_cases h : p
        · rw [if_pos h, if_pos h, VV]
        · rw [if_neg h, if_neg h, Va]
      have hifv : ∀ (p : Prop) [Decidable p], wv (if p then V else a none) = 0 := by
        intro p _
        by_cases h : p
        · rw [if_pos h, vV]
        · rw [if_neg h, na]
      have hifk : ∀ (p : Prop) [Decidable p], wk (if p then V else a none) = 0 := by
        intro p _
        by_cases h : p
        · rw [if_pos h, kV]
        · rw [if_neg h, ka]
      have hRi := fun i => hR i N.Y
      have hPi := fun i => hP i N.Y
      rcases (hT u v).1 ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, h⟩
      · simp [Va, VV, VK, V0, V1, va, vV, vK, v0, v1, ka, kV, kK, k0, k1]
      · have l : wv (a (some N.leader)) = if N.leader = N.Y then 1 else 0 := by rw [va]; simp
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Va, V1, v1, ka, k1, l]
        split_ifs <;> simp [VV, vV, kV, na, Va, ka]
      · simp [Va, VV, VK, V0, V1, va, vV, vK, v0, v1, ka, kV, kK, k0, k1]
      · have hRi := hRi i
        have hPi := hPi i
        have b1 := va (A1 i)
        have b2 := va (A2 i)
        have b3 := va (A3 i)
        have c1 := va (P1 i)
        have c2 := va (P2 i)
        have c3 := va (P3 i)
        have eB := vB i
        have e0 := vD0 i
        have e1 : wv (D1 i) = R i N.Y + if R i N.Y + 1 ≤ P i N.Y then 1 else 0 := vD1 i
        have e2 : wv (D2 i) = R i N.Y + (if R i N.Y + 1 ≤ P i N.Y then 1 else 0) +
            if R i N.Y + 2 ≤ P i N.Y then 1 else 0 := vD2 i
        have e3 : wv (D3 i) = max (R i N.Y) (P i N.Y) := vD3 i
        have e4 := vD4 i
        have e5 := vD5 i
        rw [← b1, ← b2, ← b3] at hRi
        rw [← b1, ← b2] at eB
        rw [← c1, ← c2, ← c3] at hPi
        rw [← c2, ← c3] at e4
        rw [← c3] at e5
        clear b1 b2 b3 c1 c2 c3
        have ite01 : ∀ (p : Prop) [Decidable p],
            (p ∧ (if p then 1 else 0) = 1) ∨ (¬ p ∧ (if p then 1 else 0) = 0) := by
          intro p _
          by_cases h : p <;> simp [h]
        have f1 := ite01 (R i N.Y + 1 ≤ P i N.Y)
        have f2 := ite01 (R i N.Y + 2 ≤ P i N.Y)
        have f3 := ite01 (R i N.Y + 3 ≤ P i N.Y)
        have f4 := ite01 (P i N.Y + 1 ≤ R i N.Y)
        have f5 := ite01 (P i N.Y + 2 ≤ R i N.Y)
        have f6 := ite01 (P i N.Y + 3 ≤ R i N.Y)
        have q1 : wv (a (A1 i)) ≤ 1 ∧ wv (a (A2 i)) ≤ 1 ∧ wv (a (A3 i)) ≤ 1 ∧ wv (a (P1 i)) ≤ 1 ∧
            wv (a (P2 i)) ≤ 1 ∧ wv (a (P3 i)) ≤ 1 := by
          simp only [va]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Va, VB, VD0, VD1,
          VD2, VD3, VD4, VD5, ka, kB, kD0, kD1, kD2, kD3, kD4, kD5,
          eB, e0, e1, e2, e3, e4, e5, hifV, hifv, hifk, na, and_true] <;>
        omega
    omega
  have hifd : ∀ X (p : Prop) [Decidable p], wd X (if p then V else a none) = 0 := by
    intro X p _
    by_cases h : p
    · rw [if_pos h, dV]
    · rw [if_neg h, da]; simp
  have hift : ∀ j (p : Prop) [Decidable p], wt j (if p then V else a none) = 0 := by
    intro j p _
    by_cases h : p
    · rw [if_pos h, tV]
    · rw [if_neg h, ta]
  have hifm : ∀ (p : Prop) [Decidable p], wm (if p then V else a none) = 0 := by
    intro p _
    by_cases h : p
    · rw [if_pos h, mV]
    · rw [if_neg h, ma]
  have hdn : ∀ X, wd X (a none) = 0 := fun X => by rw [da]; simp
  have hdec : ∀ c d, N'.Step c d →
      (dec d = dec c ∧ ∀ j, ∑ z, d z * wt j z ≤ ∑ z, c z * wt j z) ∨
      ∃ i, R i ≤ dec c ∧ dec d = dec c - R i + P i ∧
        ∀ j, j ≠ i → ∑ z, d z * wt j z ≤ ∑ z, c z * wt j z := by
    intro c d hs
    obtain ⟨u, v, ht, hle, rfl⟩ := (hS c d).1 hs
    have e1 := fun X => weight_step (wd X) c u v hle
    have e2 := fun j => weight_step (wt j) c u v hle
    have quiet : (∀ X, (u.map (wd X)).sum = (v.map (wd X)).sum) →
        (∀ j, (v.map (wt j)).sum ≤ (u.map (wt j)).sum) →
        (dec (fun z => c z - u.count z + v.count z) = dec c ∧
          ∀ j, ∑ z, (c z - u.count z + v.count z) * wt j z ≤ ∑ z, c z * wt j z) := by
      intro h1 h2
      refine ⟨funext fun X => ?_, fun j => ?_⟩
      · have := e1 X
        have := h1 X
        show ∑ z, (c z - u.count z + v.count z) * wd X z = ∑ z, c z * wd X z
        omega
      · have := e2 j
        have := h2 j
        omega
    rcases (hT u v).1 ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, h⟩
    · exact .inl (quiet (fun X => by simp [d0, dK, d1]) (fun j => by simp [t0, tK, t1]))
    · refine .inl (quiet (fun X => ?_) (fun j => ?_))
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, d1, hifd, da,
          Option.some.injEq]
        split_ifs <;> rfl
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, t1, ta, hift]
        omega
    · exact .inl (quiet (fun X => by simp [da, dK]) (fun j => by simp [ta, tK]))
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl (quiet (fun X => by simp [da, dB]) (fun j => by simp [ta, tB]))
      · exact .inl (quiet (fun X => by simp [da, dB]) (fun j => by simp [ta, tB]))
      · refine .inr ⟨i, fun X => ?_, funext fun X => ?_, fun j hj => ?_⟩
        · have h1 := weight_le (wd X) c _ hle
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, da, dB] at h1
          have := hR i X
          show R i X ≤ ∑ z, c z * wd X z
          omega
        · have h1 := weight_le (wd X) c _ hle
          have h2 := e1 X
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, da, dB, dD0] at h1 h2
          have := hR i X
          show ∑ z, (c z - List.count z [B i, a (A3 i)] + List.count z [D0 i]) * wd X z =
            ∑ z, c z * wd X z - R i X + P i X
          omega
        · have h2 := e2 j
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ta, tB, tD0,
            if_neg hj.symm] at h2
          show ∑ z, (c z - List.count z [B i, a (A3 i)] + List.count z [D0 i]) * wt j z ≤ _
          omega
      all_goals
        refine .inl (quiet (fun X => ?_) (fun j => ?_)) <;>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hifd, hift, hdn, da, ta,
          dD0, dD1, dD2, dD3, dD4, dD5, tD0, tD1, tD2, tD3, tD4, tD5, hP] <;> omega
  -- states with no unfinished work
  have hzero : ∀ c, ms c = 0 → ∀ z, wm z ≠ 0 → c z = 0 := by
    intro c h z hz
    have h1 := weight_ge wm c z
    have h2 : c z * wm z = 0 := by
      have : ∑ z, c z * wm z = 0 := h
      omega
    exact (Nat.mul_eq_zero.1 h2).resolve_right hz
  have hclean : ∀ c, ms c = 0 → ∀ X, dec c X = c (a (some X)) := by
    intro c h X
    show ∑ z, c z * wd X z = _
    rw [Finset.sum_eq_single (a (some X))]
    · rw [da]; simp
    · intro z _ hz
      rcases hc z with ⟨o, rfl⟩ | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
        ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have : o ≠ some X := fun e => hz (by rw [e])
        rw [da, if_neg this, mul_zero]
      · rw [dV, mul_zero]
      · rw [dK, mul_zero]
      all_goals rw [hzero c h _ (by simp [m0, m1, mB, mD0, mD1, mD2, mD3, mD4, mD5]), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbal : ∀ c, ms c = 0 → ∑ z, c z * wv z = dec c N.Y := by
    intro c h
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases hc z with ⟨o, rfl⟩ | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
        ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [da, va]
    · rw [dV, vV]
    · rw [dK, vK]
    all_goals rw [hzero c h _ (by simp [m0, m1, mB, mD0, mD1, mD2, mD3, mD4, mD5]), zero_mul, zero_mul]
  -- once the decoded output is fixed, the new output is fixed too
  have hquiet : ∀ c d, N'.Step c d → (∀ i, 0 < ∑ z, c z * wt i z → R i N.Y = P i N.Y) →
      ∑ z, c z * wl z = 0 → d V = c V ∧ ∑ z, d z * wl z = 0 := by
    intro c d hs htag hl
    obtain ⟨u, v, ht, hle, rfl⟩ := (hS c d).1 hs
    have e1 := weight_step wV c u v hle
    have e2 := weight_step wl c u v hle
    have g2 := weight_le wl c u hle
    have g3 := fun i => weight_le (wt i) c u hle
    have key : (u.map wV).sum = (v.map wV).sum ∧ (v.map wl).sum = 0 := by
      rcases (hT u v).1 ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, h⟩
      · simp [l0] at g2; omega
      · simp [l1] at g2; omega
      · simp [Va, VK, la, lK]
      · have g3 := g3 i
        have htag := htag i
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [Va, VB, lB]
        · simp [Va, VB, la]
        · simp [Va, VB, VD0, lD0]
        all_goals
          have hq : R i N.Y = P i N.Y := htag (by
            refine lt_of_lt_of_le ?_ g3
            simp [tD0, tD1, tD2, tD3, tD4, tD5])
          simp [hq, Va, VD0, VD1, VD2, VD3, VD4, VD5, la, lD1, lD2, lD3, lD4, lD5]
    have k1 := hVsum c
    have k2 : ∑ z, (c z - u.count z + v.count z) * wV z = c V - u.count V + v.count V :=
      hVsum (fun z => c z - u.count z + v.count z)
    refine ⟨?_, ?_⟩
    · show c V - u.count V + v.count V = c V
      omega
    · show ∑ z, (c z - u.count z + v.count z) * wl z = 0
      omega
  have hK : ∀ c, Inv c → c L0 = 0 → 0 < c K := by
    rintro c ⟨_, h⟩ h0
    by_contra hn
    have : ∑ z, c z * wk z = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      rcases hc z with ⟨o, rfl⟩ | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
        ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [ka, mul_zero]
      · rw [kV, mul_zero]
      · rw [Nat.eq_zero_of_not_pos hn, zero_mul]
      · rw [h0, zero_mul]
      · rw [k1, mul_zero]
      all_goals simp only [kB, kD0, kD1, kD2, kD3, kD4, kD5, mul_zero]
    omega
  have hinj : ∀ o o', a o = a o' → o = o' := by
    intro o o' h
    obtain ⟨w, h1, _⟩ := hw (fun p => if p = o then 1 else 0) 0 0 0 0 (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    have h2 := h1 o
    have h3 := h1 o'
    rw [h, h3] at h2
    by_contra hne
    simp [Ne.symm hne] at h2
  -- the filler can be made at will
  have hfill : ∀ c : Fin n → ℕ, 0 < c K → ∀ m : ℕ,
      N'.Reach c (fun z => c z + if z = a none then m else 0) := by
    intro c hcK m
    induction m with
    | zero =>
      have e : (fun z => c z + if z = a none then 0 else 0) = c := funext fun z => by simp
      rw [e]; exact Relation.ReflTransGen.refl
    | succ m ih =>
      refine ih.tail ((hS _ _).2 ⟨[K], [K, a none], (hT _ _).2 (.inr (.inr (.inl ⟨rfl, rfl⟩))),
        fun z => ?_, funext fun z => ?_⟩)
      · by_cases h : K = z
        · subst h; simp; omega
        · simp [h]
      · have h1 : List.count z [K] ≤ c z := by
          by_cases h : K = z
          · subst h; simp; omega
          · simp [h]
        have h2 : List.count z [K, a none] = List.count z [K] + if z = a none then 1 else 0 := by
          rw [show [K, a none] = [K] ++ [a none] from rfl, List.count_append]
          by_cases h : a none = z
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [h2]
        split_ifs <;> omega
  have hreachInv : ∀ c d, Inv c → N'.Reach c d → Inv d := by
    intro c d h hr
    induction hr with
    | refl => exact h
    | tail _ hs ih => exact hinv _ _ ih hs
  have hfillsum : ∀ (w c : Fin n → ℕ) (m : ℕ), w (a none) = 0 →
      ∑ z, (c z + if z = a none then m else 0) * w z = ∑ z, c z * w z := by
    intro w c m h
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · rw [hz, h, mul_zero, mul_zero]
    · rw [add_zero]
  -- one more piece of unfinished work is removed
  have hprog : ∀ c, Inv c → ms c ≠ 0 →
      ∃ d, N'.Reach c d ∧ dec d = dec c ∧ ms d < ms c := by
    intro c hI hne
    have gen : ∀ (b : Fin n → ℕ) (u v : List (Fin n)), T u v → (∀ z, u.count z ≤ b z) →
        (∀ X, (u.map (wd X)).sum = (v.map (wd X)).sum) → (v.map wm).sum < (u.map wm).sum →
        ∃ d, N'.Step b d ∧ dec d = dec b ∧ ms d < ms b := by
      intro b u v ht hle h1 h2
      refine ⟨_, (hS _ _).2 ⟨u, v, ht, hle, rfl⟩, funext fun X => ?_, ?_⟩
      · have := weight_step (wd X) b u v hle
        have := h1 X
        show ∑ z, (b z - u.count z + v.count z) * wd X z = ∑ z, b z * wd X z
        omega
      · have := weight_step wm b u v hle
        show ∑ z, (b z - u.count z + v.count z) * wm z < ∑ z, b z * wm z
        omega
    by_cases h0 : c L0 = 0
    swap
    · obtain ⟨d, hs, h1, h2⟩ := gen c [L0] [K, L1] ((hT _ _).2 (.inl ⟨rfl, rfl⟩))
        (single_le (by omega)) (fun X => by simp [d0, dK, d1]) (by simp [m0, mK, m1])
      exact ⟨d, .single hs, h1, h2⟩
    have hKc := hK c hI h0
    let b : Fin n → ℕ := fun z => c z + if z = a none then 1 else 0
    have hb : N'.Reach c b := hfill c hKc 1
    have hbd : dec b = dec c := funext fun X => hfillsum (wd X) c 1 (by rw [da]; simp)
    have hbm : ms b = ms c := hfillsum wm c 1 (ma none)
    have hbI : Inv b := hreachInv c b hI hb
    have hbc : ∀ z, c z ≤ b z := fun z => Nat.le_add_right _ _
    have hbn : 0 < b (a none) := by simp [b]
    have hbV : b V = ∑ z, b z * wv z := (hVsum b).symm.trans hbI.1
    suffices h : ∃ d, N'.Step b d ∧ dec d = dec b ∧ ms d < ms b by
      obtain ⟨d, hs, h1, h2⟩ := h
      exact ⟨d, hb.tail hs, h1.trans hbd, by omega⟩
    have hz : ∃ z, c z * wm z ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hne (Finset.sum_eq_zero fun z _ => hn z)
    obtain ⟨z, hz⟩ := hz
    have hcz : 0 < c z := Nat.pos_of_ne_zero fun h => hz (by rw [h, zero_mul])
    have hwz : wm z ≠ 0 := fun h => hz (by rw [h, mul_zero])
    have hbz : 0 < b z := lt_of_lt_of_le hcz (hbc z)
    have hge := weight_ge wv b z
    have hge' : wv z ≤ b z * wv z := Nat.le_mul_of_pos_left _ hbz
    have hDa : ∀ z, wm z ≠ 0 → ∀ o, z ≠ a o := fun z h o e => h (by rw [e, ma])
    have hDV : ∀ z, wm z ≠ 0 → z ≠ V := fun z h e => h (by rw [e, mV])
    have hin : ∀ (p : Prop) [Decidable p], (p → 0 < wv z) →
        ∀ y, List.count y [z, if p then V else a none] ≤ b y := by
      intro p _ hp
      by_cases h : p
      · rw [if_pos h]
        exact pair_le (hDV z hwz) hbz (by have := hp h; omega)
      · rw [if_neg h]
        exact pair_le (hDa z hwz none) hbz hbn
    rcases hc z with ⟨o, rfl⟩ | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
        ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact absurd (ma o) hwz
    · exact absurd mV hwz
    · exact absurd mK hwz
    · omega
    · refine gen b _ _ ((hT _ _).2 (.inr (.inl ⟨rfl, rfl⟩))) (single_le hbz) (fun X => ?_) ?_
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, d1, hifd, da,
          Option.some.injEq]
        split_ifs <;> rfl
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, m1, ma, hifm]
        omega
    · exact gen b _ _ ((hT _ _).2 (.inr (.inr (.inr ⟨i, .inr (.inl ⟨rfl, rfl⟩)⟩)))) (single_le hbz)
        (fun X => by simp [da, dB]) (by simp [ma, mB])
    · refine gen b _ _ ((hT _ _).2 (.inr (.inr (.inr ⟨i, .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩))))
        (pair_le (hDa _ hwz none) hbz hbn) (fun X => ?_) ?_ <;>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hifd, hifm, hdn, da, dD0, dD1, ma, mD0, mD1] <;> omega
    · refine gen b _ _ ((hT _ _).2 (.inr (.inr (.inr ⟨i, .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))⟩))))
        (pair_le (hDa _ hwz none) hbz hbn) (fun X => ?_) ?_ <;>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hifd, hifm, hdn, da, dD1, dD2, ma, mD1, mD2] <;> omega
    · refine gen b _ _ ((hT _ _).2 (.inr (.inr (.inr ⟨i, .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))⟩))))
        (pair_le (hDa _ hwz none) hbz hbn) (fun X => ?_) ?_ <;>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hifd, hifm, hdn, da, dD2, dD3, ma, mD2, mD3] <;> omega
    · refine gen b _ _ ((hT _ _).2 (.inr (.inr (.inr ⟨i, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))⟩))))
        (hin _ fun h => by rw [vD3]; omega) (fun X => ?_) ?_ <;>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hifd, hifm, hdn, da, dD3, dD4, ma, mD3, mD4, hP] <;> omega
    · refine gen b _ _ ((hT _ _).2 (.inr (.inr (.inr ⟨i, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))⟩))))
        (hin _ fun h => by rw [vD4, if_pos h]; omega) (fun X => ?_) ?_ <;>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hifd, hifm, hdn, da, dD4, dD5, ma, mD4, mD5] <;> omega
    · refine gen b _ _ ((hT _ _).2 (.inr (.inr (.inr ⟨i, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))))⟩))))
        (hin _ fun h => by rw [vD5, if_pos h]; omega) (fun X => ?_) ?_ <;>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hifd, hifm, hdn, da, dD5, ma, mD5] <;> omega
  have hfin : ∀ m c, ms c ≤ m → Inv c → ∃ d, N'.Reach c d ∧ dec d = dec c ∧ ms d = 0 := by
    intro m
    induction m with
    | zero => exact fun c h _ => ⟨c, .refl, rfl, by omega⟩
    | succ m ih =>
      intro c h hI
      by_cases h0 : ms c = 0
      · exact ⟨c, .refl, rfl, h0⟩
      · obtain ⟨d, h1, h2, h3⟩ := hprog c hI h0
        obtain ⟨e, h4, h5, h6⟩ := ih d (by omega) (hreachInv c d hI h1)
        exact ⟨e, h1.trans h4, h5.trans h2, h6⟩
  -- every reaction of the old network can be carried out
  have hfwd1 : ∀ c d, Inv c → N.Step (dec c) d → ∃ e, N'.Reach c e ∧ dec e = d := by
    intro c d hI hs
    obtain ⟨c0, r0, q0, z0⟩ := hfin _ c le_rfl hI
    have hI0 := hreachInv c c0 hI r0
    rw [← q0] at hs
    obtain ⟨i, hle, rfl⟩ := (hN _ _).1 hs
    have hKc := hK c0 hI0 (hzero c0 z0 L0 (by rw [m0]; norm_num))
    let b : Fin n → ℕ := fun z => c0 z + if z = a none then 3 else 0
    have hb : N'.Reach c0 b := hfill c0 hKc 3
    have hbd : dec b = dec c0 := funext fun X => hfillsum (wd X) c0 3 (by rw [da]; simp)
    have h3 : ∀ z, List.count z [a (A1 i), a (A2 i)] + List.count z [a (A3 i)] ≤ b z := by
      intro z
      by_cases hz : ∃ o, z = a o
      · obtain ⟨o, rfl⟩ := hz
        have e : ∀ o', (a o' = a o) = (o' = o) := fun o' =>
          propext ⟨hinj o' o, fun h => by rw [h]⟩
        simp only [List.count_cons, List.count_nil, beq_iff_eq, e]
        cases o with
        | none => simp only [b, if_true]; split_ifs <;> omega
        | some X =>
          have h1 : R i X ≤ dec c0 X := hle X
          rw [hclean c0 z0 X, hR] at h1
          have : b (a (some X)) = c0 (a (some X)) := by
            simp only [b]
            rw [if_neg (fun h => by simpa using hinj _ _ h)]; omega
          omega
      · push Not at hz
        rw [List.count_eq_zero_of_not_mem, List.count_eq_zero_of_not_mem]
        · omega
        · simpa using hz _
        · simpa using ⟨hz _, hz _⟩
    let b1 : Fin n → ℕ := fun z =>
      b z - List.count z [a (A1 i), a (A2 i)] + List.count z [B i]
    have s1 : N'.Step b b1 := (hS _ _).2 ⟨_, _, (hT _ _).2 (.inr (.inr (.inr ⟨i, .inl ⟨rfl, rfl⟩⟩))),
      fun z => by have := h3 z; omega, rfl⟩
    have hBa : B i ≠ a (A3 i) := fun h => by
      have h1 := mB i
      rw [h, ma] at h1
      omega
    have s2 : N'.Step b1 (fun z => b1 z - List.count z [B i, a (A3 i)] + List.count z [D0 i]) :=
      (hS _ _).2 ⟨_, _, (hT _ _).2 (.inr (.inr (.inr ⟨i, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩))),
        fun z => by
          have h1 := h3 z
          have h2 : List.count z [B i, a (A3 i)] = List.count z [B i] + List.count z [a (A3 i)] := by
            rw [← List.count_append]; rfl
          show _ ≤ b z - List.count z [a (A1 i), a (A2 i)] + List.count z [B i]
          omega, rfl⟩
    refine ⟨_, (r0.trans hb).trans ((Relation.ReflTransGen.single s1).tail s2), funext fun X => ?_⟩
    have w1 := weight_step (wd X) b [a (A1 i), a (A2 i)] [B i] (fun z => by have := h3 z; omega)
    have w2 := weight_step (wd X) b1 [B i, a (A3 i)] [D0 i] (((fun z => by
          have h1 := h3 z
          have h2 : List.count z [B i, a (A3 i)] = List.count z [B i] + List.count z [a (A3 i)] := by
            rw [← List.count_append]; rfl
          show _ ≤ b z - List.count z [a (A1 i), a (A2 i)] + List.count z [B i]
          omega)))
    have w3 : ∑ z, b z * wd X z = dec c0 X := congrFun hbd X
    have w4 : R i X ≤ dec c0 X := hle X
    have w5 := hR i X
    have w6 : ∑ z, b1 z * wd X z = ∑ z, (b z - List.count z [a (A1 i), a (A2 i)] +
      List.count z [B i]) * wd X z := rfl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, da, dB, dD0] at w1 w2
    show ∑ z, (b1 z - List.count z [B i, a (A3 i)] + List.count z [D0 i]) * wd X z =
      dec c0 X - R i X + P i X
    omega
  have hfwd : ∀ c d, Inv c → N.Reach (dec c) d → ∃ e, N'.Reach c e ∧ dec e = d := by
    intro c d hI hr
    induction hr with
    | refl => exact ⟨c, .refl, rfl⟩
    | tail _ hs ih =>
      obtain ⟨e, h1, h2⟩ := ih
      rw [← h2] at hs
      obtain ⟨e', h3, h4⟩ := hfwd1 e _ (hreachInv c e hI h1) hs
      exact ⟨e', h1.trans h3, h4⟩
  have hstart : ∀ w : Fin n → ℕ, ∑ z, N'.start z * w z = w L0 := by
    intro w
    simp only [CRN.start, hlead]
    simp
  have hstartI : Inv N'.start := ⟨by rw [hstart, hstart, V0, v0], by rw [hstart, k0]⟩
  have hstartd : dec N'.start = N.start := funext fun X => by
    show ∑ z, N'.start z * wd X z = _
    rw [hstart, d0]
    simp only [CRN.start, eq_comm]
  have hback : ∀ c, N'.Reach N'.start c → N.Reach N.start (dec c) := by
    intro c hr
    induction hr with
    | refl => rw [hstartd]; exact .refl
    | tail _ hs ih =>
      rcases hdec _ _ hs with ⟨h, _⟩ | ⟨i, h1, h2, _⟩
      · rw [h]; exact ih
      · exact ih.tail ((hN _ _).2 ⟨i, h1, h2⟩)
  intro c hr
  have hI := hreachInv _ c hstartI hr
  obtain ⟨d, hd, hfix⟩ := hst (dec c) (hback c hr)
  obtain ⟨e0, q1, q2⟩ := hfwd c d hI hd
  obtain ⟨e, q3, q4, q5⟩ := hfin _ e0 le_rfl (hreachInv c e0 hI q1)
  have hed : dec e = d := q4.trans q2
  have hIe := hreachInv e0 e (hreachInv c e0 hI q1) q3
  refine ⟨e, q1.trans q3, fun g hg => ?_⟩
  rw [hYV]
  have main : N.Reach d (dec g) ∧ (∀ i, 0 < ∑ z, g z * wt i z → R i N.Y = P i N.Y) ∧
      ∑ z, g z * wl z = 0 ∧ g V = x := by
    induction hg with
    | refl =>
      refine ⟨by rw [hed]; exact .refl, fun i h => ?_, ?_, ?_⟩
      · exfalso
        have : ∑ z, e z * wt i z = 0 := Finset.sum_eq_zero fun z _ => by
          rcases hc z with ⟨o, rfl⟩ | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
            ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [ta, mul_zero]
          · rw [tV, mul_zero]
          · rw [tK, mul_zero]
          all_goals rw [hzero e q5 _ (by simp [m0, m1, mB, mD0, mD1, mD2, mD3, mD4, mD5]), zero_mul]
        omega
      · refine Finset.sum_eq_zero fun z _ => ?_
        rcases hc z with ⟨o, rfl⟩ | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ |
            ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [la, mul_zero]
        · rw [lV, mul_zero]
        · rw [lK, mul_zero]
        all_goals rw [hzero e q5 _ (by simp [m0, m1, mB, mD0, mD1, mD2, mD3, mD4, mD5]), zero_mul]
      · refine (hVsum e).symm.trans (hIe.1.trans ((hbal e q5).trans ?_))
        rw [hed]
        exact hfix d .refl
    | @tail g g' _ hs ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      obtain ⟨j1, j2⟩ := hquiet g g' hs i2 i3
      rcases hdec _ _ hs with ⟨h, ht⟩ | ⟨i, h1, h2, ht⟩
      · exact ⟨by rw [h]; exact i1, fun i hi => i2 i (lt_of_lt_of_le hi (ht i)), j2, by omega⟩
      · have hr' : N.Reach d (dec g') := i1.tail ((hN _ _).2 ⟨i, h1, h2⟩)
        refine ⟨hr', fun j hj => ?_, j2, by omega⟩
        by_cases hji : j = i
        · subst hji
          have a1 : dec g N.Y = x := hfix _ i1
          have a2 : dec g N.Y - R j N.Y + P j N.Y = x :=
            (congrFun h2 N.Y).symm.trans (hfix _ hr')
          have a3 : R j N.Y ≤ dec g N.Y := h1 N.Y
          omega
        · exact i2 j (lt_of_lt_of_le hj (ht j hji))
  exact main.2.2.2

/-- Every small network can be replaced by a bimolecular network without inflow, with `9 r + 3`
reactions, that stably generates the same number. -/
lemma to_bimolecular {s : ℕ} (N : CRN s) (x : ℕ) (hs : N.Small) (hst : N.StablyGenerates x) :
    ∃ (n : ℕ) (N' : CRN n),
      (∀ ρ ∈ N'.reactions, (∃ X, 0 < ρ.reac X) ∧ ∑ X, ρ.reac X ≤ 2 ∧ ∑ X, ρ.prod X ≤ 2) ∧
      N'.StablyGenerates x ∧ N'.reactions.length = 9 * N.reactions.length + 3 := by
  have triple : ∀ f : Fin s → ℕ, ∑ X, f X ≤ 3 → ∃ p q t : Option (Fin s), ∀ X,
      f X = (if p = some X then 1 else 0) + (if q = some X then 1 else 0) +
        (if t = some X then 1 else 0) := by
    intro f hf
    obtain ⟨l, hl, hc⟩ := pad_list 3 f hf
    obtain ⟨p, q, t, rfl⟩ := List.length_eq_three.1 hl
    refine ⟨p, q, t, fun X => ?_⟩
    rw [← hc X]
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    omega
  choose A1 A2 A3 hA using fun i : Fin N.reactions.length =>
    triple (N.reactions.get i).reac (hs _ (List.get_mem _ _)).1
  choose P1 P2 P3 hP using fun i : Fin N.reactions.length =>
    triple (N.reactions.get i).prod (hs _ (List.get_mem _ _)).2
  let r := N.reactions.length
  let e := Fintype.equivFin (Option (Fin s) ⊕ (Fin 4 ⊕ (Fin r × Fin 7)))
  let a : Option (Fin s) → Fin _ := fun o => e (.inl o)
  let g : Fin 4 → Fin _ := fun k => e (.inr (.inl k))
  let h : Fin r → Fin 7 → Fin _ := fun i k => e (.inr (.inr (i, k)))
  let R : Fin r → ℕ := fun i => (N.reactions.get i).reac N.Y
  let P : Fin r → ℕ := fun i => (N.reactions.get i).prod N.Y
  let rx : List (List (Fin _) × List (Fin _)) :=
    [([g 2], [g 1, g 3]), ([g 3], [a (some N.leader), if N.leader = N.Y then g 0 else a none]),
      ([g 1], [g 1, a none])] ++
    (List.finRange r).flatMap fun i =>
      [([a (A1 i), a (A2 i)], [h i 0]), ([h i 0], [a (A1 i), a (A2 i)]),
        ([h i 0, a (A3 i)], [h i 1]),
        ([h i 1, a none], [h i 2, if R i + 1 ≤ P i then g 0 else a none]),
        ([h i 2, a none], [h i 3, if R i + 2 ≤ P i then g 0 else a none]),
        ([h i 3, a none], [h i 4, if R i + 3 ≤ P i then g 0 else a none]),
        ([h i 4, if P i + 1 ≤ R i then g 0 else a none], [h i 5, a (P1 i)]),
        ([h i 5, if P i + 2 ≤ R i then g 0 else a none], [h i 6, a (P2 i)]),
        ([h i 6, if P i + 3 ≤ R i then g 0 else a none], [a (P3 i)])]
  let N' : CRN _ := ⟨rx.map fun p => ⟨fun z => p.1.count z, fun z => p.2.count z⟩, g 2, g 0⟩
  have hsz : ∀ p ∈ rx, (∃ z, z ∈ p.1) ∧ p.1.length ≤ 2 ∧ p.2.length ≤ 2 := by
    intro p hp
    simp only [rx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap] at hp
    rcases hp with (rfl | rfl | rfl) | ⟨i, _, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      exact ⟨⟨_, List.mem_cons_self⟩, by simp, by simp⟩
  have hlen : ∀ u : List (Fin (Fintype.card (Option (Fin s) ⊕ (Fin 4 ⊕ (Fin r × Fin 7))))),
      ∑ z, u.count z = u.length := by
    intro u
    have := count_weight (fun _ => 1) u
    simpa using this
  refine ⟨_, N', ?_, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hρ
    obtain ⟨⟨z, hz⟩, h1, h2⟩ := hsz p hp
    exact ⟨⟨z, List.count_pos_iff.2 hz⟩, (hlen p.1).trans_le h1, (hlen p.2).trans_le h2⟩
  · refine sim_core N N' x (fun i => (N.reactions.get i).reac) (fun i => (N.reactions.get i).prod)
      A1 A2 A3 P1 P2 P3 ?_ hA hP a (g 0) (g 1) (g 2) (g 3) (fun i => h i 0) (fun i => h i 1)
      (fun i => h i 2) (fun i => h i 3) (fun i => h i 4) (fun i => h i 5) (fun i => h i 6)
      ?_ ?_ (fun u v => (u, v) ∈ rx) ?_ ?_ rfl rfl hst
    · intro c d
      constructor
      · rintro ⟨ρ, hρ, h1, h2⟩
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hρ
        exact ⟨i, h1, h2⟩
      · rintro ⟨i, h1, h2⟩
        exact ⟨_, List.get_mem _ _, h1, h2⟩
    · intro f v k l0 l1 b d0 d1 d2 d3 d4 d5
      refine ⟨fun z => Sum.elim f (Sum.elim ![v, k, l0, l1] fun p =>
        ![b p.1, d0 p.1, d1 p.1, d2 p.1, d3 p.1, d4 p.1, d5 p.1] p.2) (e.symm z), ?_⟩
      refine ⟨fun o => ?_, ?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
        fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
      simp only [a, g, h, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] <;> rfl
    · intro z
      obtain ⟨y, rfl⟩ := e.surjective z
      rcases y with o | k | ⟨i, k⟩
      · exact .inl ⟨o, rfl⟩
      · right
        fin_cases k
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr (.inl rfl)))
      · right; right; right; right; right
        fin_cases k
        · exact .inl ⟨i, rfl⟩
        · exact .inr (.inl ⟨i, rfl⟩)
        · exact .inr (.inr (.inl ⟨i, rfl⟩))
        · exact .inr (.inr (.inr (.inl ⟨i, rfl⟩)))
        · exact .inr (.inr (.inr (.inr (.inl ⟨i, rfl⟩))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨i, rfl⟩)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨i, rfl⟩)))))
    · intro u v
      simp only [rx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_finRange, true_and, Prod.mk.injEq, or_assoc, R, P]
    · intro c d
      constructor
      · rintro ⟨ρ, hρ, h1, h2⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hρ
        exact ⟨p.1, p.2, hp, h1, h2⟩
      · rintro ⟨u, v, hp, h1, h2⟩
        exact ⟨_, List.mem_map.2 ⟨(u, v), hp, rfl⟩, h1, h2⟩
  · simp [N', rx, List.length_flatMap, r]
    omega

/-- The bimolecular step gives the statement for every small network, inflow included. -/
lemma all_of_bimolecular (h : OMA.R_counting_molecules_halting_versus_stable_R1.H1) :
    ∃ C : ℕ, ∀ (x : ℕ) (s : ℕ) (N : CRN s), 4 ≤ x → 1 ≤ N.reactions.length → N.Small →
      N.StablyGenerates x →
      ∃ (s' : ℕ) (N' : CRN s'), N'.Small ∧ N'.HaltinglyGenerates x ∧
        N'.reactions.length ≤ C * N.reactions.length := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C * 12, fun x s N hx hr hs hst => ?_⟩
  obtain ⟨n, N', h1, h2, h3⟩ := to_bimolecular N x hs hst
  obtain ⟨m, M, h4, h5, h6⟩ := hC x n N' hx (by omega) h1 h2
  refine ⟨m, M, h4, h5, h6.trans ?_⟩
  rw [h3, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem main : H1 → H2 → OMA.R_counting_molecules_halting_versus_stable_R1.H2 := by
  intro h1 h2
  obtain ⟨C, hC⟩ := all_of_bimolecular (bimolecular_step h1 h2)
  exact ⟨C, fun x s N hx hr hs _ _ hst => hC x s N hx hr hs hst⟩

end OMA.R_counting_molecules_halting_versus_stable_R1_H2_R1
