import OMAStatements.S_mo_490824

-- Reduction mo-490824.R1 of Is the Burnside group exact?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_490824_R1

open OMA.S_mo_490824
open scoped Pointwise Classical

/- Use the ordinary word distance for the two standard generators.
A contains the identity, so its powers are closed word balls.

The two questions concern finite paths. Only the indicated initial
segments of the sequences are used. The constants may depend on n.

First, a long geodesic that stays at distance at least 7m / 16 from
the identity has radial oscillation at least m / 16. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
    let A : Finset (BurnsideGroup n) :=
      {1, PresentedGroup.of (0 : Fin 2), PresentedGroup.of (1 : Fin 2),
        (PresentedGroup.of (0 : Fin 2))⁻¹, (PresentedGroup.of (1 : Fin 2))⁻¹}
    let d := fun x y : BurnsideGroup n => sInf {i : ℕ | x⁻¹ * y ∈ A ^ i}
    ∃ a : ℕ, ∀ m : ℕ, a ≤ m → ∀ p : ℕ → BurnsideGroup n,
      (∀ i < m, d (p i) (p (i + 1)) ≤ 1) → d (p 0) (p m) = m →
      (∀ i ≤ m, 7 * m ≤ 16 * d 1 (p i)) →
      ∃ i ≤ m, ∃ j ≤ m, m + 16 * d 1 (p i) ≤ 16 * d 1 (p j)

/- Second, consider K + 1 jumps of size at most r losing less than r
in total distance. Suppose some point on a shortest path between
the endpoints is farther than 1 / 64 of their distance from the chain.
Find a geodesic of length at least 64s within distance s of the
chain, for some s at least r. Its endpoints are free. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
    let A : Finset (BurnsideGroup n) :=
      {1, PresentedGroup.of (0 : Fin 2), PresentedGroup.of (1 : Fin 2),
        (PresentedGroup.of (0 : Fin 2))⁻¹, (PresentedGroup.of (1 : Fin 2))⁻¹}
    let d := fun x y : BurnsideGroup n => sInf {i : ℕ | x⁻¹ * y ∈ A ^ i}
    ∃ K b : ℕ, 64 ≤ K ∧
    ∀ r : ℕ, b ≤ r → ∀ x : ℕ → BurnsideGroup n,
      (∀ i < K + 1, d (x i) (x (i + 1)) ≤ r) → K * r < d (x 0) (x (K + 1)) →
      (∃ w : BurnsideGroup n, d (x 0) w + d w (x (K + 1)) = d (x 0) (x (K + 1)) ∧
        ∀ j ≤ K + 1, d (x 0) (x (K + 1)) < 64 * d w (x j)) →
      ∃ s ≥ r, ∃ m ≥ 64 * s, ∃ p : ℕ → BurnsideGroup n,
        (∀ i < m, d (p i) (p (i + 1)) ≤ 1) ∧ d (p 0) (p m) = m ∧
        ∀ i ≤ m, ∃ j ≤ K + 1, d (p i) (x j) ≤ s

/- We use these estimates to bound displacement inside radial windows.
For L equal to (K + 1) ^ j the reachable set in L jumps of size R lies in a
word ball of radius M equal to K ^ j R. Average the uniform measures of
the reachable sets over jump counts below L and over W window centers.
For a move of size T the variation is at most

  4 M log(card A) / L + 2 T / W.

Choose W first, then the jump bound R, then j. -/
variable {G : Type} [Group G]

lemma genA (n : ℕ) (x : BurnsideGroup n) :
    ∃ i : ℕ, x ∈ ({1, PresentedGroup.of (0 : Fin 2), PresentedGroup.of (1 : Fin 2),
      (PresentedGroup.of (0 : Fin 2))⁻¹, (PresentedGroup.of (1 : Fin 2))⁻¹} :
      Finset (BurnsideGroup n)) ^ i := by
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective _ x
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, by simp⟩
  | of b => exact ⟨1, by fin_cases b <;> simp [PresentedGroup.of]⟩
  | inv_of b _ => exact ⟨1, by fin_cases b <;> simp [PresentedGroup.of]⟩
  | mul a b ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨i + j, by rw [map_mul, pow_add]; exact Finset.mul_mem_mul hi hj⟩

/- A chain staying in the same radial window cannot be nearly straight.
The scale s of the geodesic can exceed the step bound r. -/
lemma window_step (d : G → G → ℕ)
    (dr : ∀ x y, d 1 x ≤ d 1 y + d x y ∧ d 1 y ≤ d 1 x + d x y)
    {a b K : ℕ}
    (osc : ∀ m : ℕ, a ≤ m → ∀ p : ℕ → G,
      (∀ i < m, d (p i) (p (i + 1)) ≤ 1) → d (p 0) (p m) = m →
      ∃ i ≤ m, ∃ j ≤ m, m + 16 * d 1 (p i) ≤ 16 * d 1 (p j))
    (shadow : ∀ r : ℕ, b ≤ r → ∀ x : ℕ → G,
      (∀ i < K + 1, d (x i) (x (i + 1)) ≤ r) → K * r < d (x 0) (x (K + 1)) →
      ∃ s ≥ r, ∃ m ≥ 64 * s, ∃ p : ℕ → G,
        (∀ i < m, d (p i) (p (i + 1)) ≤ 1) ∧ d (p 0) (p m) = m ∧
        ∀ i ≤ m, ∃ j ≤ K + 1, d (p i) (x j) ≤ s)
    {W k r : ℕ} (hr : a + b + 4 * W + 1 ≤ r) (x : ℕ → G)
    (hx : ∀ i ≤ K + 1, d 1 (x i) ≤ k + 2 * W ∧ k ≤ d 1 (x i) + 2 * W)
    (hs : ∀ i < K + 1, d (x i) (x (i + 1)) ≤ r) :
    d (x 0) (x (K + 1)) ≤ K * r := by
  by_contra! h
  obtain ⟨s,hsr,m,hm,p,hp,he,ht⟩ := shadow r (by omega) x hs h
  obtain ⟨i,hi,j,hj,ho⟩ := osc m (by omega) p hp he
  obtain ⟨u,hu,hiu⟩ := ht i hi
  obtain ⟨v,hv,hjv⟩ := ht j hj
  have := (dr (p i) (x u)).2
  have := (dr (p j) (x v)).1
  have := (hx u hu).2
  have := (hx v hv).1
  omega

/- Replacing K + 1 consecutive blocks by one saves a factor of K / (K + 1)
in displacement at each iteration. -/
lemma window_iter (d : G → G → ℕ) {K R W : ℕ} (hK : 1 ≤ K)
    (step : ∀ k r : ℕ, R ≤ r → ∀ x : ℕ → G,
      (∀ i ≤ K + 1, d 1 (x i) ≤ k + 2 * W ∧ k ≤ d 1 (x i) + 2 * W) →
      (∀ i < K + 1, d (x i) (x (i + 1)) ≤ r) → d (x 0) (x (K + 1)) ≤ K * r)
    (k j : ℕ) (x : ℕ → G)
    (hx : ∀ i ≤ (K + 1) ^ j, d 1 (x i) ≤ k + 2 * W ∧ k ≤ d 1 (x i) + 2 * W)
    (hs : ∀ i < (K + 1) ^ j, d (x i) (x (i + 1)) ≤ R) :
    d (x 0) (x ((K + 1) ^ j)) ≤ K ^ j * R := by
  induction j generalizing x with
  | zero => simpa using hs 0 (by simp)
  | succ j ih =>
    let L := (K + 1) ^ j
    have hmul (i : ℕ) (hi : i ≤ K + 1) : L * i ≤ (K + 1) ^ (j + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ hi
    have hR : R ≤ K ^ j * R := Nat.le_mul_of_pos_left _ (by positivity)
    have hu := step k _ hR (fun i => x (L * i)) (fun i hi => hx _ (hmul i hi))
    have hh : ∀ i < K + 1, d (x (L * i)) (x (L * (i + 1))) ≤ K ^ j * R := by
      intro i hi
      have hlim := hmul (i + 1) hi
      rw [Nat.mul_succ] at hlim ⊢
      have hh := ih (fun t => x (L * i + t)) (fun t ht => hx _ (by change t ≤ L at ht; omega))
        (fun t ht => by
          rw [← Nat.add_assoc]
          exact hs _ (by change t < L at ht; omega))
      simpa [L] using hh
    simpa [L, pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hu hh

lemma radial_spread (d : G → G → ℕ) (sym : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) {a : ℕ}
    (far : ∀ m : ℕ, a ≤ m → ∀ p : ℕ → G,
      (∀ i < m, d (p i) (p (i + 1)) ≤ 1) → d (p 0) (p m) = m →
      (∀ i ≤ m, 7 * m ≤ 16 * d 1 (p i)) →
      ∃ i ≤ m, ∃ j ≤ m, m + 16 * d 1 (p i) ≤ 16 * d 1 (p j)) :
    ∀ m : ℕ, a ≤ m → ∀ p : ℕ → G,
      (∀ i < m, d (p i) (p (i + 1)) ≤ 1) → d (p 0) (p m) = m →
      ∃ i ≤ m, ∃ j ≤ m, m + 16 * d 1 (p i) ≤ 16 * d 1 (p j) := by
  intro m hm p hp he
  by_cases h : ∀ i ≤ m, 7 * m ≤ 16 * d 1 (p i)
  · exact far m hm p hp he h
  push Not at h
  obtain ⟨i,hi,hlt⟩ := h
  have htr := tri (p 0) 1 (p m)
  rw [he,sym (p 0) 1] at htr
  refine ⟨i,hi,?_⟩
  by_cases hu : d 1 (p 0) ≤ d 1 (p m)
  · exact ⟨m,le_rfl,by omega⟩
  · exact ⟨0,Nat.zero_le _,by omega⟩

variable [DecidableEq G]

/- Extract an actual word path, allowing padding by the identity. -/
lemma word_path (A : Finset G) (d : G → G → ℕ)
    (hb : ∀ x y r, d x y ≤ r ↔ x⁻¹ * y ∈ A ^ r)
    (x y : G) (m : ℕ) (h : d x y ≤ m) :
    ∃ p : ℕ → G, p 0 = x ∧ p m = y ∧ ∀ i < m, d (p i) (p (i + 1)) ≤ 1 := by
  induction m generalizing x with
  | zero =>
    have he := (hb _ _ _).mp h
    simp at he
    have hh := congrArg (fun z => x * z) he
    exact ⟨fun _ => x, rfl, by simpa using hh.symm, by simp⟩
  | succ m ih =>
    have he := (hb _ _ _).mp h
    rw [pow_succ'] at he
    obtain ⟨u,hu,v,hv,heq⟩ := Finset.mem_mul.mp he
    have hxy : d (x * u) y ≤ m := by
      apply (hb _ _ _).mpr
      rw [mul_inv_rev, mul_assoc, ← heq, inv_mul_cancel_left]
      exact hv
    obtain ⟨q,hq,hy,hs⟩ := ih _ hxy
    refine ⟨(fun i => Nat.casesOn i x q), rfl, hy, ?_⟩
    rintro (_|i) hi
    · change d x (q 0) ≤ 1
      rw [hq,hb,pow_one,inv_mul_cancel_left]
      exact hu
    · exact hs i (by omega)

lemma on_chord {X : Type} (d : X → X → ℕ) (zero : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (p : ℕ → X) (m : ℕ) (hs : ∀ i < m, d (p i) (p (i + 1)) ≤ 1)
    (he : d (p 0) (p m) = m) (i : ℕ) (hi : i ≤ m) :
    d (p 0) (p i) + d (p i) (p m) = m := by
  have h (j k : ℕ) (hk : j + k ≤ m) : d (p j) (p (j + k)) ≤ k := by
    induction k with
    | zero => simp [zero]
    | succ k ih =>
      have ht := tri (p j) (p (j + k)) (p (j + k + 1))
      have hu := hs (j + k) (by omega)
      exact ht.trans (Nat.add_le_add (ih (by omega)) hu)
  have h₁ := h 0 i (by omega)
  have h₂ := h i (m-i) (by omega)
  rw [zero_add] at h₁
  rw [Nat.add_sub_of_le hi] at h₂
  have ht := tri (p 0) (p i) (p m)
  omega

/- If the entire chord is close, use that chord. The geometric
hypothesis only deals with a point far from the chain. -/
lemma find_segment (A : Finset G) (d : G → G → ℕ)
    (hb : ∀ x y r, d x y ≤ r ↔ x⁻¹ * y ∈ A ^ r)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    {b K : ℕ} (hK : 64 ≤ K)
    (far : ∀ r : ℕ, b ≤ r → ∀ x : ℕ → G,
      (∀ i < K + 1, d (x i) (x (i + 1)) ≤ r) → K * r < d (x 0) (x (K + 1)) →
      (∃ w : G, d (x 0) w + d w (x (K + 1)) = d (x 0) (x (K + 1)) ∧
        ∀ j ≤ K + 1, d (x 0) (x (K + 1)) < 64 * d w (x j)) →
      ∃ s ≥ r, ∃ m ≥ 64 * s, ∃ p : ℕ → G,
        (∀ i < m, d (p i) (p (i + 1)) ≤ 1) ∧ d (p 0) (p m) = m ∧
        ∀ i ≤ m, ∃ j ≤ K + 1, d (p i) (x j) ≤ s) :
    ∀ r : ℕ, b ≤ r → ∀ x : ℕ → G,
      (∀ i < K + 1, d (x i) (x (i + 1)) ≤ r) → K * r < d (x 0) (x (K + 1)) →
      ∃ s ≥ r, ∃ m ≥ 64 * s, ∃ p : ℕ → G,
        (∀ i < m, d (p i) (p (i + 1)) ≤ 1) ∧ d (p 0) (p m) = m ∧
        ∀ i ≤ m, ∃ j ≤ K + 1, d (p i) (x j) ≤ s := by
  intro r hr x hx hd
  let D := d (x 0) (x (K + 1))
  have hD : 64 * r ≤ D := (Nat.mul_le_mul_right r hK).trans hd.le
  have zero (u : G) : d u u = 0 := Nat.eq_zero_of_le_zero
    ((hb u u 0).mpr (by simp))
  obtain ⟨p,hp,hq,hs⟩ := word_path A d hb (x 0) (x (K + 1)) D le_rfl
  have he : d (p 0) (p D) = D := by rw [hp,hq]
  by_cases h : ∀ i ≤ D, ∃ j ≤ K + 1, d (p i) (x j) ≤ D / 64
  · exact ⟨D / 64, by omega, D, by omega, p, hs, he, h⟩
  · push Not at h
    obtain ⟨i,hi,hfar⟩ := h
    have e := on_chord d zero tri p D hs he i hi
    rw [hp,hq] at e
    apply far r hr x hx hd
    refine ⟨p i,e,?_⟩
    intro j hj
    have := hfar j hj
    change D < 64 * _
    omega

lemma word_facts (A : Finset G) (h1 : 1 ∈ A) (hi : ∀ x ∈ A, x⁻¹ ∈ A)
    (hg : ∀ x : G, ∃ i : ℕ, x ∈ A ^ i) :
    let d := fun x y : G => sInf {i : ℕ | x⁻¹ * y ∈ A ^ i}
    (∀ x y r, d x y ≤ r ↔ x⁻¹ * y ∈ A ^ r) ∧
    (∀ x y, d x y = d y x) ∧
    (∀ x y z, d x z ≤ d x y + d y z) := by
  intro d
  have hball (x y : G) (r : ℕ) : d x y ≤ r ↔ x⁻¹ * y ∈ A ^ r := by
    refine ⟨fun h => Finset.pow_subset_pow_right h1 h ?_, fun h => Nat.sInf_le h⟩
    exact Nat.sInf_mem (s := {i : ℕ | x⁻¹ * y ∈ A ^ i}) (hg _)
  have hinv (r : ℕ) (x : G) (hx : x ∈ A ^ r) : x⁻¹ ∈ A ^ r := by
    induction r generalizing x with
    | zero => simp at hx; simp [hx]
    | succ r ih =>
      rw [pow_succ] at hx
      obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_mul.mp hx
      rw [mul_inv_rev, pow_succ']
      exact Finset.mul_mem_mul (hi _ hv) (ih _ hu)
  have swap (x y : G) : d y x ≤ d x y := by
    apply (hball _ _ _).mpr
    simpa using hinv _ _ ((hball x y _).mp le_rfl)
  refine ⟨hball, fun x y => le_antisymm (swap y x) (swap x y), ?_⟩
  intro x y z
  apply (hball _ _ _).mpr
  rw [pow_add]
  simpa [mul_assoc] using Finset.mul_mem_mul ((hball x y _).mp le_rfl)
    ((hball y z _).mp le_rfl)

/- B k x j consists of endpoints reachable from x in j jumps of size
at most R, with every vertex in the window of radius 2W around k. -/
lemma window_balls (d : G → G → ℕ) (A : Finset G)
    (hb : ∀ x y r, d x y ≤ r ↔ x⁻¹ * y ∈ A ^ r) (h1 : 1 ∈ A)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (W R : ℕ) :
    ∃ B : ℕ → G → ℕ → Finset G,
      (∀ k x j, d 1 x ≤ k + 2 * W → k ≤ d 1 x + 2 * W → (B k x j).Nonempty) ∧
      (∀ k x j u, u ∈ B k x j → d x u ≤ j * R) ∧
      (∀ k x y j, d 1 x ≤ k + 2 * W → k ≤ d 1 x + 2 * W → d x y ≤ R →
        B k y j ⊆ B k x (j + 1)) ∧
      (∀ k x j u, u ∈ B k x j → ∃ p : ℕ → G, p 0 = x ∧ p j = u ∧
        (∀ i ≤ j, d 1 (p i) ≤ k + 2 * W ∧ k ≤ d 1 (p i) + 2 * W) ∧
        ∀ i < j, d (p i) (p (i + 1)) ≤ R) := by
  have self (x : G) (r : ℕ) : d x x ≤ r := (hb _ _ _).mpr (by
    rw [inv_mul_cancel]
    exact Finset.one_mem_pow h1)
  let P (k : ℕ) (x : G) (j : ℕ) (u : G) := ∃ p : ℕ → G, p 0 = x ∧ p j = u ∧
      (∀ i ≤ j, d 1 (p i) ≤ k + 2 * W ∧ k ≤ d 1 (p i) + 2 * W) ∧
      ∀ i < j, d (p i) (p (i + 1)) ≤ R
  let B (k : ℕ) (x : G) (j : ℕ) :=
    ((A ^ (j * R)).image (fun v => x * v)).filter (P k x j)
  have mem (k : ℕ) (x : G) (j : ℕ) (u : G) :
      u ∈ B k x j ↔ d x u ≤ j * R ∧ P k x j u := by
    rw [hb]
    simp only [B, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,hp⟩
      exact ⟨by simpa, hp⟩
    · exact fun h => ⟨⟨_, h.1, mul_inv_cancel_left _ _⟩, h.2⟩
  refine ⟨B, ?_, fun k x j u h => ((mem k x j u).mp h).1, ?_,
    fun k x j u h => ((mem k x j u).mp h).2⟩
  · intro k x j h h'
    exact ⟨x,(mem _ _ _ _).mpr ⟨self _ _,fun _ => x,rfl,rfl,fun _ _ => ⟨h,h'⟩,
      fun _ _ => self _ _⟩⟩
  · intro k x y j h h' hxy u hu
    obtain ⟨hyu,p,hp0,hpj,hp,hs⟩ := (mem _ _ _ _).mp hu
    apply (mem _ _ _ _).mpr
    refine ⟨(tri _ y _).trans ?_, (fun i => Nat.casesOn i x p), rfl, hpj, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · rintro (_|i) hi
      · exact ⟨h,h'⟩
      · exact hp i (by omega)
    · rintro (_|i) hi
      · exact show d x (p 0) ≤ R by rwa [hp0]
      · exact hs i (by omega)

section Averaging
variable {X : Type}
open Finset

lemma mean_bound (U : Finset X) (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |∑ x ∈ U, f x| ≤ (U.card : ℝ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using U.sum_le_card_nsmul (fun x => |f x|) 1 (fun i _ => hf i)

variable [DecidableEq X]

lemma mean_nested {U V : Finset X} (hu : U.Nonempty) (h : U ⊆ V)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(∑ x ∈ U, f x) / U.card - (∑ x ∈ V, f x) / V.card| ≤
      2 * (Real.log V.card - Real.log U.card) := by
  have ha : 0 < (U.card : ℝ) := by exact_mod_cast card_pos.mpr hu
  have hab : (U.card : ℝ) ≤ V.card := by exact_mod_cast card_le_card h
  have hb := ha.trans_le hab
  have hlo := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hlo
  have hd : |∑ x ∈ V \ U, f x| ≤ (V.card : ℝ) - U.card := by
    simpa only [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)] using
      mean_bound (V \ U) f hf
  have hm : |(∑ x ∈ U, f x) / U.card| ≤ 1 := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul]
    exact mean_bound U f hf
  have hsplit : (∑ x ∈ U, f x) / U.card - (∑ x ∈ V, f x) / V.card =
      (1 - (U.card : ℝ) / V.card) * ((∑ x ∈ U, f x) / U.card) -
      (∑ x ∈ V \ U, f x) / V.card := by
    rw [← sum_sdiff h (f := f)]
    field_simp
    ring
  have hp : 0 ≤ 1 - (U.card : ℝ) / V.card := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  rw [hsplit]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg hp, abs_div _ (V.card : ℝ), abs_of_pos hb]
  have hh : |∑ x ∈ V \ U, f x| / (V.card : ℝ) ≤ 1 - U.card / (V.card : ℝ) := by
    have eq : 1 - (U.card : ℝ) / V.card = (V.card - (U.card : ℝ)) / V.card := by
      rw [sub_div, div_self hb.ne']
    rw [eq]
    exact div_le_div_of_nonneg_right hd hb.le
  linarith [mul_le_mul_of_nonneg_left hm hp]

/- Compare both uniform measures to the one on their union. The log
increments sum to a bound using just the two final cardinalities. -/
lemma ball_mean {B C : ℕ → Finset X} (L : ℕ)
    (hne : ∀ i, (B i).Nonempty) (hne' : ∀ i, (C i).Nonempty)
    (hB : ∀ i, B i ∪ C i ⊆ B (i + 1)) (hC : ∀ i, B i ∪ C i ⊆ C (i + 1))
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(∑ i ∈ range L, (∑ x ∈ B i, f x) / (B i).card) -
      (∑ i ∈ range L, (∑ x ∈ C i, f x) / (C i).card)| ≤
      2 * (Real.log (B L).card + Real.log (C L).card) := by
  let g (i : ℕ) := Real.log (B i).card + Real.log (C i).card
  have hlog {U V : Finset X} (hu : U.Nonempty) (h : U ⊆ V) :
      Real.log U.card ≤ Real.log V.card :=
    Real.log_le_log (by exact_mod_cast card_pos.mpr hu) (by exact_mod_cast card_le_card h)
  have g₀ : 0 ≤ g 0 :=
    add_nonneg (Real.log_nonneg (by exact_mod_cast card_pos.mpr (hne 0)))
      (Real.log_nonneg (by exact_mod_cast card_pos.mpr (hne' 0)))
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ i ∈ range L, 2 * (g (i + 1) - g i)) (sum_le_sum ?_) ?_
  · intro i _
    let U := B i ∪ C i
    have hp : (B i) ⊆ U := subset_union_left
    have hq : (C i) ⊆ U := subset_union_right
    apply (abs_sub_le _ ((∑ x ∈ U, f x) / U.card) _).trans
    rw [abs_sub_comm _ ((∑ x ∈ C i, f x) / (C i).card)]
    apply (add_le_add (mean_nested (hne i) hp f hf) (mean_nested (hne' i) hq f hf)).trans
    have hu := (hne i).mono hp
    dsimp [g]
    linarith [hlog hu (hB i), hlog hu (hC i)]
  · rw [← mul_sum, sum_range_sub]
    change _ ≤ 2 * g L
    linarith
end Averaging

open Finset

lemma bounded_sum {X : Type} (S : Finset X) (f : X → ℝ) {b : ℝ}
    (h : ∀ x ∈ S, |f x| ≤ b) : |∑ x ∈ S, f x| ≤ S.card * b := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [nsmul_eq_mul] using S.sum_le_card_nsmul (fun x => |f x|) b h

lemma shift_right (W : ℕ) {f : ℕ → ℝ} {b : ℝ} (hf : ∀ i, |f i| ≤ b)
    {u v : ℕ} (h : u ≤ v) :
    |(∑ i ∈ Ico u (u + W), f i) - (∑ i ∈ Ico v (v + W), f i)| ≤
      2 * ((v-u : ℕ) : ℝ) * b := by
  have eq : (∑ i ∈ Ico u (u + W), f i) - (∑ i ∈ Ico v (v + W), f i) =
      (∑ i ∈ Ico u v, f i) - (∑ i ∈ Ico (u + W) (v + W), f i) := by
    rw [sum_Ico_eq_sub _ (Nat.le_add_right _ _), sum_Ico_eq_sub _ (Nat.le_add_right _ _),
        sum_Ico_eq_sub _ h, sum_Ico_eq_sub _ (Nat.add_le_add_right h W)]
    ring
  rw [eq]
  apply (abs_sub _ _).trans
  refine (add_le_add (bounded_sum _ _ (fun i _ => hf i))
    (bounded_sum _ _ (fun i _ => hf i))).trans ?_
  simp only [Nat.card_Ico, Nat.add_sub_add_right]
  exact le_of_eq (by ring)

lemma shift_window (W T : ℕ) {f g : ℕ → ℝ} {b c : ℝ} (hb : 0 ≤ b)
    (hg : ∀ i, |g i| ≤ b) {u v : ℕ} (hu : u ≤ v + T) (hv : v ≤ u + T)
    (hclose : ∀ i ∈ Ico u (u + W), |f i - g i| ≤ c) :
    |(∑ i ∈ Ico u (u + W), f i) - (∑ i ∈ Ico v (v + W), g i)| ≤
      W * c + 2 * (T : ℝ) * b := by
  apply (abs_sub_le _ (∑ i ∈ Ico u (u + W), g i) _).trans
  apply add_le_add
  · rw [← sum_sub_distrib]
    simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using
      bounded_sum _ (fun i => f i - g i) hclose
  · have hT (i : ℕ) (hi : i ≤ T) : 2 * (i : ℝ) * b ≤ 2 * (T : ℝ) * b := by
      gcongr
    rcases le_total u v with h|h
    · exact (shift_right W hg h).trans (hT _ (by omega))
    · rw [abs_sub_comm]
      exact (shift_right W hg h).trans (hT _ (by omega))

section Kernels
variable {X : Type}

lemma dual_l1 (ξ η : X →₀ ℝ) :
    ∃ f : X → ℝ, (∀ x, |f x| ≤ 1) ∧
      l1Dist ξ η = Finsupp.linearCombination ℝ f ξ - Finsupp.linearCombination ℝ f η := by
  let f : X → ℝ := fun x => if 0 ≤ (ξ-η) x then 1 else -1
  refine ⟨f, fun x => by unfold f; split_ifs <;> simp, ?_⟩
  rw [← map_sub, Finsupp.linearCombination_apply]
  unfold l1Dist Finsupp.sum
  refine Finset.sum_congr rfl (fun x _ => ?_)
  dsimp only [f, smul_eq_mul]
  split
  · rename_i h
    rw [abs_of_nonneg h, mul_one]
  · rename_i h
    rw [abs_of_neg (not_le.mp h), mul_neg_one]
end Kernels

/- The inner average is uniform on a reachable set. The outer averages
range over lengths and window centers. -/
lemma kernels (l : G → ℕ) (B : ℕ → G → ℕ → Finset G) (F : Finset G)
    {W L : ℕ} (hW : 0 < W) (hL : 0 < L)
    (hne : ∀ x k, k ∈ Ico (l x) (l x + W) → ∀ i, (B k x i).Nonempty)
    (hF : ∀ k x i, i < L → ∀ u ∈ B k x i, x⁻¹ * u ∈ F) :
    ∃ ξ : G → G →₀ ℝ,
      (∀ s u, 0 ≤ ξ s u) ∧ (∀ s, ((ξ s).sum fun _ a => a) = 1) ∧
      (∀ s u, ξ s u ≠ 0 → s⁻¹ * u ∈ F) ∧
      ∀ x (f : G → ℝ), Finsupp.linearCombination ℝ f (ξ x) =
        (∑ k ∈ Ico (l x) (l x + W),
          ∑ i ∈ range L, (∑ y ∈ B k x i, f y) / (B k x i).card) / (W * (L : ℝ)) := by
  let ξ (x : G) : G →₀ ℝ := ((W : ℝ) * L)⁻¹ •
    ∑ k ∈ Ico (l x) (l x + W), ∑ i ∈ range L,
      ((B k x i).card : ℝ)⁻¹ • ∑ y ∈ B k x i, Finsupp.single y (1 : ℝ)
  have evalξ (x : G) (f : G → ℝ) : Finsupp.linearCombination ℝ f (ξ x) =
        (∑ k ∈ Ico (l x) (l x + W),
          ∑ i ∈ range L, (∑ y ∈ B k x i, f y) / (B k x i).card) / (W * (L : ℝ)) := by
    simp only [ξ, map_smul, map_sum, Finsupp.linearCombination_single, smul_eq_mul, one_mul,
      div_eq_inv_mul]
  refine ⟨ξ, ?_, ?_, ?_, evalξ⟩
  · intro x u
    simp only [ξ, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    refine mul_nonneg (by positivity) (sum_nonneg fun k _ => sum_nonneg fun i _ =>
      mul_nonneg (by positivity) (sum_nonneg fun y _ => ?_))
    split <;> norm_num
  · intro x
    have h := evalξ x (fun _ => 1)
    have e (k : ℕ) (hk : k ∈ Ico (l x) (l x + W)) (i : ℕ) :
        (∑ _ ∈ B k x i, (1 : ℝ)) / (B k x i).card = 1 := by
      have hp : 0 < ((B k x i).card : ℝ) := by exact_mod_cast card_pos.mpr (hne x k hk i)
      simp [hp.ne']
    rw [Finsupp.linearCombination_apply] at h
    simp only [smul_eq_mul, mul_one] at h
    rw [h, div_eq_iff (by positivity : (W : ℝ) * L ≠ 0)]
    calc
      _ = ∑ _ ∈ Ico (l x) (l x + W), ∑ _ ∈ range L, (1 : ℝ) :=
        sum_congr rfl fun k hk => sum_congr rfl fun i _ => e k hk i
      _ = _ := by simp
  · intro x u
    contrapose!
    intro hu
    simp only [ξ, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun k _ => sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
    refine sum_eq_zero fun y hy => if_neg ?_
    rintro rfl
    exact hu (hF k x i (mem_range.mp hi) y hy)

lemma choose_depth {K : ℕ} (hK : 1 ≤ K) (R : ℕ) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ j : ℕ, 4 * (((K ^ j * R : ℕ) : ℝ) * c) < ((K + 1 : ℕ) ^ j : ℕ) * (ε / 2) := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have hp : (1 : ℝ) < ((K : ℝ) + 1) / K := (one_lt_div hk).mpr (by linarith)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (8 * (R : ℝ) * c / ε) hp
  rw [div_pow, div_lt_div_iff₀ he (pow_pos hk j)] at hj
  refine ⟨j, ?_⟩
  push_cast
  linarith

lemma mean_all {X : Type} (B : ℕ → X → ℕ → Finset X) (x : X) (L k : ℕ)
    (f : X → ℝ) (hf : ∀ u, |f u| ≤ 1) :
    |∑ i ∈ range L, (∑ u ∈ B k x i, f u) / (B k x i).card| ≤ (L : ℝ) := by
  have h (i : ℕ) : |(∑ u ∈ B k x i, f u) / (B k x i).card| ≤ 1 := by
    rcases (B k x i).eq_empty_or_nonempty with hz | hp
    · simp [hz]
    have hc : 0 < ((B k x i).card : ℝ) := by exact_mod_cast card_pos.mpr hp
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc, one_mul]
    exact mean_bound _ _ hf
  simpa using bounded_sum (range L) (fun i => (∑ u ∈ B k x i, f u) / (B k x i).card)
    (fun i _ => h i)

/- The radial windows overlap. A move from x to y shifts the averaging
interval by at most T, so at most T terms at either end are lost. -/
lemma variation {X : Type} [DecidableEq X] (l : X → ℕ) (B : ℕ → X → ℕ → Finset X)
    (ξ : X → X →₀ ℝ) {W L T : ℕ} {Z ε : ℝ}
    (hW : 0 < W) (hL : 0 < L) (hw : 2 * (T : ℝ) < W * (ε/2))
    (hz : 4 * Z < L * (ε/2))
    (hev : ∀ x (f : X → ℝ), Finsupp.linearCombination ℝ f (ξ x) =
        (∑ k ∈ Ico (l x) (l x + W),
          ∑ i ∈ range L, (∑ y ∈ B k x i, f y) / (B k x i).card) / (W * (L : ℝ)))
    (x y : X) (hx : l x ≤ l y + T) (hy : l y ≤ l x + T)
    (near : ∀ k ∈ Ico (l x) (l x + W),
      (∀ i, (B k x i).Nonempty) ∧ (∀ i, (B k y i).Nonempty) ∧
      (∀ i, B k x i ∪ B k y i ⊆ B k x (i + 1)) ∧
      (∀ i, B k x i ∪ B k y i ⊆ B k y (i + 1)) ∧
      Real.log (B k x L).card ≤ Z ∧ Real.log (B k y L).card ≤ Z) :
    l1Dist (ξ x) (ξ y) < ε := by
  obtain ⟨f,hf,eq⟩ := dual_l1 (ξ x) (ξ y)
  let m (x : X) (k : ℕ) := ∑ i ∈ range L, (∑ u ∈ B k x i, f u) / (B k x i).card
  have hclose (k : ℕ) (hk : k ∈ Ico (l x) (l x + W)) : |m x k - m y k| ≤ 4 * Z := by
    obtain ⟨u,v,p,q,z,t⟩ := near k hk
    exact (ball_mean L u v p q f hf).trans (by linarith)
  have h := shift_window W T (f := m x) (g := m y) (Nat.cast_nonneg L)
    (fun i => mean_all B y L i f hf) hx hy hclose
  rw [eq, hev, hev, ← sub_div, div_lt_iff₀ (by positivity : 0 < (W : ℝ) * L)]
  apply lt_of_le_of_lt ((le_abs_self _).trans h)
  linarith [mul_lt_mul_of_pos_left hz (by positivity : 0 < (W : ℝ)),
    mul_lt_mul_of_pos_right hw (by positivity : 0 < (L : ℝ))]

/- The displacement estimate bounds the intrinsic ball by an ambient
word ball. Exponential ambient growth suffices here. -/
lemma exact_of_windows (A : Finset G) (h1 : 1 ∈ A) (d : G → G → ℕ)
    (hb : ∀ x y r, d x y ≤ r ↔ x⁻¹ * y ∈ A ^ r)
    (sym : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    {a b K : ℕ} (hK : 1 ≤ K)
    (osc : ∀ m : ℕ, a ≤ m → ∀ p : ℕ → G,
      (∀ i < m, d (p i) (p (i + 1)) ≤ 1) → d (p 0) (p m) = m →
      ∃ i ≤ m, ∃ j ≤ m, m + 16 * d 1 (p i) ≤ 16 * d 1 (p j))
    (shadow : ∀ r : ℕ, b ≤ r → ∀ x : ℕ → G,
      (∀ i < K + 1, d (x i) (x (i + 1)) ≤ r) → K * r < d (x 0) (x (K + 1)) →
      ∃ s ≥ r, ∃ m ≥ 64 * s, ∃ p : ℕ → G,
        (∀ i < m, d (p i) (p (i + 1)) ≤ 1) ∧ d (p 0) (p m) = m ∧
        ∀ i ≤ m, ∃ j ≤ K + 1, d (p i) (x j) ≤ s) : IsExactGroup G := by
  intro E ε he
  let T := E.sup (d 1)
  obtain ⟨W,hW'⟩ := exists_nat_gt ((T : ℝ) + 4 * T/ε)
  have hT : T < W := by
    have h : 0 ≤ 4 * (T : ℝ)/ε := by positivity
    exact_mod_cast (show (T : ℝ) < W by linarith)
  have hW : 0 < W := by omega
  have hw : 2 * (T : ℝ) < W * (ε/2) := by
    have h : 4 * (T : ℝ) / ε < W := by linarith [Nat.cast_nonneg (α := ℝ) T]
    rw [div_lt_iff₀ he] at h
    linarith
  let R := a + b + 4 * W + 1
  have hTR : T ≤ R := by dsimp [R]; omega
  obtain ⟨j,hz⟩ := choose_depth hK R (Real.log A.card) he
  let L := (K + 1) ^ j
  let M := K ^ j * R
  have hL : 0 < L := by unfold L; positivity
  have zero (x : G) : d x x ≤ R := (hb x x R).mpr (by
    rw [inv_mul_cancel]
    exact one_mem_pow h1)
  have dr (x y : G) : d 1 x ≤ d 1 y + d x y ∧ d 1 y ≤ d 1 x + d x y :=
    ⟨by rw [sym x y]; exact tri _ _ _, tri _ _ _⟩
  obtain ⟨B,hne,hs,hu,hp⟩ := window_balls d A hb h1 tri W R
  have size (k : ℕ) (x : G) (ne : (B k x L).Nonempty) :
      Real.log (B k x L).card ≤ (M : ℝ) * Real.log A.card := by
    have sub : (B k x L).card ≤ (A ^ M).card := by
      refine card_le_card_of_injOn (fun y => x⁻¹ * y) ?_
        (Set.injOn_of_injective (mul_right_injective _))
      intro y hy
      obtain ⟨p,hx,hy',hband,hstep⟩ := hp k x L y hy
      have h := window_iter d (R := R) (W := W) hK
        (fun _ _ hr => window_step d dr osc shadow hr) k j p hband hstep
      apply (hb _ _ _).mp
      rw [← hx, ← hy']
      exact h
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast card_pos.mpr ne)
    exact_mod_cast sub.trans card_pow_le
  have n (x : G) (k : ℕ) (hk : k ∈ Ico (d 1 x) (d 1 x + W)) (i : ℕ) :
      (B k x i).Nonempty := by
    obtain ⟨h,h'⟩ := mem_Ico.mp hk
    exact hne _ _ _ (by omega) (by omega)
  have supp (k : ℕ) (x : G) (i : ℕ) (hi : i < L) (u : G) (hm : u ∈ B k x i) :
      x⁻¹ * u ∈ A ^ (L * R) :=
    (hb _ _ _).mp ((hs _ _ _ _ hm).trans (Nat.mul_le_mul_right R hi.le))
  obtain ⟨ξ,hp₀,hm,hF,hev⟩ := kernels (d 1) B _ hW hL n supp
  refine ⟨_,ξ,hp₀,hm,hF,?_⟩
  intro x y hxy
  have hdist : d x y ≤ T := by
    have h : d 1 (x⁻¹ * y) ≤ T := le_sup (f := d 1) hxy
    rw [hb] at h ⊢
    simpa using h
  have hr := dr x y
  refine variation _ B ξ hW hL hw hz hev x y (by omega) (by omega) ?_
  intro k hk
  obtain ⟨hu₁,hu₂⟩ := mem_Ico.mp hk
  have xn := fun i => hne k x i (by omega) (by omega)
  have yn := fun i => hne k y i (by omega) (by omega)
  have hd : d y x ≤ R := (sym y x).le.trans (hdist.trans hTR)
  exact ⟨xn, yn,
    fun i => union_subset (hu k x x i (by omega) (by omega) (zero x))
      (hu k x y i (by omega) (by omega) (hdist.trans hTR)),
    fun i => union_subset (hu k y x i (by omega) (by omega) hd)
      (hu k y y i (by omega) (by omega) (zero y)),
    size k x (xn _), size k y (yn _)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_490824.main := by
  rintro ⟨N,hN⟩ ⟨M,hM⟩
  refine ⟨max N M, fun n hn ho => ?_⟩
  obtain ⟨a,osc⟩ := hN n (le_trans (le_max_left _ _) hn) ho
  obtain ⟨K,b,hK,shadow⟩ := hM n (le_trans (le_max_right _ _) hn) ho
  let A : Finset (BurnsideGroup n) :=
    {1, PresentedGroup.of (0 : Fin 2), PresentedGroup.of (1 : Fin 2),
      (PresentedGroup.of (0 : Fin 2))⁻¹, (PresentedGroup.of (1 : Fin 2))⁻¹}
  have hi : ∀ x ∈ A, x⁻¹ ∈ A := by
    intro x hx
    simp only [A, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp [A]
  have h1 : 1 ∈ A := by simp [A]
  obtain ⟨hb,hs,ht⟩ := word_facts A h1 hi (genA n)
  exact exact_of_windows A h1 _ hb hs ht (by omega : 1 ≤ K)
    (radial_spread _ hs ht osc) (find_segment A _ hb ht hK shadow)

end OMA.R_mo_490824_R1
