import OMAStatements.S_mo_269366_c2
import Mathlib

/-!
Seesaw total preorders on the nonzero vectors of naturals (MathOverflow 269366).

Outline. A lexicographic half-space and its complement are closed under addition, so a nested
family of them gives a seesaw total preorder. Conversely each lower set of a seesaw total
preorder and its complement are closed under addition; two disjoint sets of nonzero vectors of
naturals that are closed under addition are separated by one real linear form that does not
vanish on both (closure of the rational cone they span, Hahn-Banach, and a rational basis of
the span to see that the cone is not everything); induction on the dimension of the rational
span of the part where the form vanishes gives the lexicographic family. The third part compares
vectors divided by the sum of their entries in the lexicographic order.
-/

open OMA.S_mo_269366_c2

namespace OMA.P269366

theorem lex_lt_iff {m : ℕ} (v : Fin m → ℝ) :
    toLex v < 0 ↔ ∃ i, (∀ j, j < i → v j = 0) ∧ v i < 0 := Iff.rfl

theorem lex_le_iff {m : ℕ} (v : Fin m → ℝ) :
    toLex v ≤ 0 ↔ toLex v < 0 ∨ v = 0 := by
  rw [le_iff_lt_or_eq]
  exact Iff.rfl

theorem lex_cons_lt {m : ℕ} (x : ℝ) (v : Fin m → ℝ) :
    toLex (Fin.cons x v : Fin (m + 1) → ℝ) < 0 ↔ x < 0 ∨ (x = 0 ∧ toLex v < 0) := by
  rw [lex_lt_iff, lex_lt_iff]
  constructor
  · rintro ⟨i, hi, hlt⟩
    induction i using Fin.cases with
    | zero => left; simpa using hlt
    | succ i =>
      right
      refine ⟨by simpa using hi 0 (Fin.succ_pos i), i, fun j hj => ?_, by simpa using hlt⟩
      simpa using hi j.succ (Fin.succ_lt_succ_iff.2 hj)
  · rintro (h | ⟨h0, i, hi, hlt⟩)
    · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by simpa using h⟩
    · refine ⟨i.succ, fun j hj => ?_, by simpa using hlt⟩
      induction j using Fin.cases with
      | zero => simpa using h0
      | succ j => simpa using hi j (Fin.succ_lt_succ_iff.1 hj)

theorem cons_eq_zero {m : ℕ} (x : ℝ) (v : Fin m → ℝ) :
    (Fin.cons x v : Fin (m + 1) → ℝ) = 0 ↔ x = 0 ∧ v = 0 := by
  constructor
  · intro h
    refine ⟨by simpa using congrFun h 0, funext fun j => ?_⟩
    simpa using congrFun h j.succ
  · rintro ⟨rfl, rfl⟩
    funext j
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp

theorem lex_cons_le {m : ℕ} (x : ℝ) (v : Fin m → ℝ) :
    toLex (Fin.cons x v : Fin (m + 1) → ℝ) ≤ 0 ↔ x < 0 ∨ (x = 0 ∧ toLex v ≤ 0) := by
  rw [lex_le_iff, lex_le_iff, lex_cons_lt, cons_eq_zero]
  tauto

theorem forms_add {k m : ℕ} (f : Fin m → Fin k → ℝ) (a b : NZ k) :
    forms f (add a b) = forms f a + forms f b := by
  funext i
  simp [forms, add, mul_add, Finset.sum_add_distrib]

/-- A lexicographic half-space and its complement are closed under addition. -/
theorem lexcut_add {k : ℕ} {D : Set (NZ k)} (hD : IsLexCut D) :
    (∀ a b, a ∈ D → b ∈ D → add a b ∈ D) ∧ (∀ a b, a ∉ D → b ∉ D → add a b ∉ D) := by
  obtain ⟨m, f, -, rfl | rfl⟩ := hD
  · refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_⟩
    · change toLex (forms f (add a b)) < 0
      rw [forms_add]
      exact add_neg ha hb
    · change ¬ toLex (forms f (add a b)) < 0
      rw [forms_add]
      exact not_lt.2 (add_nonneg (not_lt.1 ha) (not_lt.1 hb))
  · refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_⟩
    · change toLex (forms f (add a b)) ≤ 0
      rw [forms_add]
      exact add_nonpos ha hb
    · change ¬ toLex (forms f (add a b)) ≤ 0
      rw [forms_add]
      exact not_le.2 (add_pos (not_le.1 ha) (not_le.1 hb))

/-- A nested family of lexicographic half-spaces gives a seesaw total preorder. -/
theorem seesaw_of_family {k : ℕ} (r : NZ k → NZ k → Prop) (F : Set (Set (NZ k)))
    (hF : ∀ D ∈ F, IsLexCut D) (hch : ∀ D ∈ F, ∀ D' ∈ F, D ⊆ D' ∨ D' ⊆ D)
    (hr : ∀ a b, r a b ↔ ∀ D ∈ F, b ∈ D → a ∈ D) : Seesaw r := by
  refine ⟨fun a b => ?_, fun a b c hab hbc => ?_, fun a b hab => ⟨?_, ?_⟩⟩
  · by_contra hcon
    rw [not_or, hr, hr] at hcon
    obtain ⟨h1, h2⟩ := hcon
    push Not at h1 h2
    obtain ⟨D, hD, hbD, haD⟩ := h1
    obtain ⟨D', hD', haD', hbD'⟩ := h2
    rcases hch D hD D' hD' with h | h
    · exact hbD' (h hbD)
    · exact haD (h haD')
  · rw [hr] at hab hbc ⊢
    exact fun D hD hc => hab D hD (hbc D hD hc)
  · rw [hr] at hab ⊢
    intro D hD hsum
    by_contra ha
    have hb : b ∉ D := fun hb => ha (hab D hD hb)
    exact (lexcut_add (hF D hD)).2 a b ha hb hsum
  · rw [hr] at hab ⊢
    intro D hD hb
    exact (lexcut_add (hF D hD)).1 a b (hab D hD hb) hb

/-- Part 1, as in the earlier edition: no linear order. -/
theorem part1 (k : ℕ) (hk : 0 < k) [LinearOrder (NZ k)] :
    ¬ ∀ a b : NZ k, min a b ≤ add a b ∧ add a b ≤ max a b := by
  intro h
  let a : NZ k := ⟨fun _ => 1, fun h0 => by simpa using congrFun h0 ⟨0, hk⟩⟩
  obtain ⟨h1, h2⟩ := h a a
  rw [min_self] at h1
  rw [max_self] at h2
  have he : add a a = a := le_antisymm h2 h1
  have := congrFun (congrArg Subtype.val he) ⟨0, hk⟩
  simp [add, a] at this

/-! ### Rational cones over additively closed sets of vectors -/

/-- A vector of naturals as a rational vector. -/
def io {k : ℕ} (a : Fin k → ℕ) : Fin k → ℚ := fun j => (a j : ℚ)

/-- A rational vector as a real vector. -/
def rho {k : ℕ} (v : Fin k → ℚ) : Fin k → ℝ := fun j => (v j : ℝ)

/-- The value at a vector of naturals of the real linear form with coefficients `g`. -/
def gv {k : ℕ} (g : Fin k → ℝ) (w : Fin k → ℕ) : ℝ := ∑ j, g j * (w j : ℝ)

theorem io_add {k : ℕ} (a b : Fin k → ℕ) : io (a + b) = io a + io b := by
  funext j; simp [io]

theorem io_nsmul {k : ℕ} (n : ℕ) (a : Fin k → ℕ) : io (n • a) = (n : ℚ) • io a := by
  funext j; simp [io]

theorem io_inj {k : ℕ} {a b : Fin k → ℕ} (h : io a = io b) : a = b := by
  funext j
  have := congrFun h j
  simpa [io] using this

theorem rho_add {k : ℕ} (v w : Fin k → ℚ) : rho (v + w) = rho v + rho w := by
  funext j; simp [rho]

theorem rho_smul {k : ℕ} (q : ℚ) (v : Fin k → ℚ) : rho (q • v) = (q : ℝ) • rho v := by
  funext j; simp [rho]

theorem rho_zero {k : ℕ} : rho (0 : Fin k → ℚ) = 0 := by
  funext j; simp [rho]

theorem gv_add {k : ℕ} (g : Fin k → ℝ) (a b : Fin k → ℕ) : gv g (a + b) = gv g a + gv g b := by
  simp [gv, mul_add, Finset.sum_add_distrib]

/-- The positive rational multiples of elements of `A`, written without division. -/
def PCone {k : ℕ} (A : Set (Fin k → ℕ)) : Set (Fin k → ℚ) :=
  {x | ∃ a ∈ A, ∃ N : ℕ, 0 < N ∧ (N : ℚ) • x = io a}

/-- The same with zero added. -/
def CCone {k : ℕ} (A : Set (Fin k → ℕ)) : Set (Fin k → ℚ) :=
  {x | x = 0 ∨ x ∈ PCone A}

section cone
variable {k : ℕ} {A : Set (Fin k → ℕ)} (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∈ A)
include hA

theorem nsmul_mem {a : Fin k → ℕ} (ha : a ∈ A) : ∀ n : ℕ, 0 < n → n • a ∈ A := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simpa using ha
    · rw [succ_nsmul]; exact hA _ (ih h0) _ ha

theorem pcone_add {x y : Fin k → ℚ} (hx : x ∈ PCone A) (hy : y ∈ PCone A) : x + y ∈ PCone A := by
  obtain ⟨a, ha, N, hN, hx⟩ := hx
  obtain ⟨a', ha', N', hN', hy⟩ := hy
  refine ⟨N' • a + N • a', hA _ (nsmul_mem hA ha N' hN') _ (nsmul_mem hA ha' N hN), N * N',
    Nat.mul_pos hN hN', ?_⟩
  rw [io_add, io_nsmul, io_nsmul, ← hx, ← hy]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem pcone_smul {x : Fin k → ℚ} (hx : x ∈ PCone A) {q : ℚ} (hq : 0 < q) : q • x ∈ PCone A := by
  obtain ⟨a, ha, N, hN, hx⟩ := hx
  have hnum : 0 < q.num := Rat.num_pos.2 hq
  have hp : 0 < q.num.toNat := by omega
  have hcast : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    have := Int.toNat_of_nonneg hnum.le
    exact_mod_cast congrArg (Int.cast : ℤ → ℚ) this
  refine ⟨q.num.toNat • a, nsmul_mem hA ha _ hp, N * q.den, Nat.mul_pos hN q.den_pos, ?_⟩
  rw [io_nsmul, ← hx, hcast]
  funext j
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  have hq2 : (q.den : ℚ) * q = q.num := by
    rw [mul_comm]; exact Rat.mul_den_eq_num q
  linear_combination (N : ℚ) * x j * hq2

theorem ccone_add {x y : Fin k → ℚ} (hx : x ∈ CCone A) (hy : y ∈ CCone A) : x + y ∈ CCone A := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]; exact Or.inr hx
  · exact Or.inr (pcone_add hA hx hy)

theorem ccone_smul {x : Fin k → ℚ} (hx : x ∈ CCone A) {q : ℚ} (hq : 0 ≤ q) : q • x ∈ CCone A := by
  rcases hx with rfl | hx
  · left; simp
  rcases hq.eq_or_lt with rfl | hq
  · left; simp
  · exact Or.inr (pcone_smul hA hx hq)

theorem pcone_ccone_add {x y : Fin k → ℚ} (hx : x ∈ PCone A) (hy : y ∈ CCone A) :
    x + y ∈ PCone A := by
  rcases hy with rfl | hy
  · simpa using hx
  · exact pcone_add hA hx hy

end cone

theorem ccone_zero {k : ℕ} {A : Set (Fin k → ℕ)} : (0 : Fin k → ℚ) ∈ CCone A := Or.inl rfl

theorem io_mem_pcone {k : ℕ} {A : Set (Fin k → ℕ)} {a : Fin k → ℕ} (ha : a ∈ A) :
    io a ∈ PCone A := ⟨a, ha, 1, Nat.one_pos, by simp⟩

theorem pcone_ne_zero {k : ℕ} {A : Set (Fin k → ℕ)} (hA0 : ∀ a ∈ A, a ≠ 0) {x : Fin k → ℚ}
    (hx : x ∈ PCone A) : x ≠ 0 := by
  rintro rfl
  obtain ⟨a, ha, N, -, hx⟩ := hx
  refine hA0 a ha (io_inj ?_)
  rw [← hx]
  funext j; simp [io]

theorem pcone_disjoint {k : ℕ} {A B : Set (Fin k → ℕ)}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∈ A) (hB : ∀ a ∈ B, ∀ a' ∈ B, a + a' ∈ B)
    (hdis : Disjoint A B) {x : Fin k → ℚ} (hx : x ∈ PCone A) (hy : x ∈ PCone B) : False := by
  obtain ⟨a, ha, N, hN, hx⟩ := hx
  obtain ⟨b, hb, N', hN', hy⟩ := hy
  have h : N' • a = N • b := by
    apply io_inj
    rw [io_nsmul, io_nsmul, ← hx, ← hy]
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : N' • a ∈ A := nsmul_mem hA ha N' hN'
  have h2 : N' • a ∈ B := h ▸ nsmul_mem hB hb N hN
  exact Set.disjoint_left.1 hdis h1 h2

theorem ccone_span {k : ℕ} {A : Set (Fin k → ℕ)} {S : Set (Fin k → ℚ)} (hAS : io '' A ⊆ S)
    {x : Fin k → ℚ} (hx : x ∈ CCone A) : x ∈ Submodule.span ℚ S := by
  rcases hx with rfl | ⟨a, ha, N, hN, hx⟩
  · exact Submodule.zero_mem _
  · have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    have : x = (N : ℚ)⁻¹ • io a := by rw [← hx, inv_smul_smul₀ hN']
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hAS ⟨a, ha, rfl⟩))

/-! ### Separating two disjoint additively closed sets by one real linear form -/

theorem key {k : ℕ} (A B : Set (Fin k → ℕ)) (hA0 : ∀ a ∈ A, a ≠ 0) (hB0 : ∀ a ∈ B, a ≠ 0)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∈ A) (hB : ∀ a ∈ B, ∀ a' ∈ B, a + a' ∈ B)
    (hdis : Disjoint A B) (neA : A.Nonempty) :
    ∃ g : Fin k → ℝ, (∀ a ∈ A, gv g a ≤ 0) ∧ (∀ b ∈ B, 0 ≤ gv g b) ∧
      ∃ w ∈ A ∪ B, gv g w ≠ 0 := by
  classical
  set K0 : Set (Fin k → ℚ) := {z | ∃ x ∈ CCone A, ∃ y ∈ CCone B, z = x - y} with hK0
  set Kc : Set (Fin k → ℝ) := closure (rho '' K0) with hKc
  have K0_add : ∀ z ∈ K0, ∀ z' ∈ K0, z + z' ∈ K0 := by
    rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩
    exact ⟨x + x', ccone_add hA hx hx', y + y', ccone_add hB hy hy', by abel⟩
  have K0_smul : ∀ (q : ℚ), 0 ≤ q → ∀ z ∈ K0, q • z ∈ K0 := by
    rintro q hq _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨q • x, ccone_smul hA hx hq, q • y, ccone_smul hB hy hq, by rw [smul_sub]⟩
  have Kc_add : ∀ x ∈ Kc, ∀ y ∈ Kc, x + y ∈ Kc := by
    intro x hx y hy
    refine map_mem_closure₂ (f := fun a b => a + b) continuous_add hx hy ?_
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
    exact ⟨z + z', K0_add z hz z' hz', rho_add z z'⟩
  have Kc_qsmul : ∀ (q : ℚ), 0 ≤ q → ∀ x ∈ Kc, (q : ℝ) • x ∈ Kc := by
    intro q hq x hx
    refine map_mem_closure (continuous_const_smul (q : ℝ)) hx ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨q • z, K0_smul q hq z hz, rho_smul q z⟩
  have Kc_smul : ∀ (t : ℝ), 0 ≤ t → ∀ x ∈ Kc, t • x ∈ Kc := by
    intro t ht x hx
    have hcl : IsClosed {s : ℝ | s • x ∈ Kc} :=
      isClosed_closure.preimage (continuous_id.smul continuous_const)
    have hsub : {s : ℝ | ∃ q : ℚ, 0 ≤ q ∧ s = (q : ℝ)} ⊆ {s : ℝ | s • x ∈ Kc} := by
      rintro _ ⟨q, hq, rfl⟩
      exact Kc_qsmul q hq x hx
    refine closure_minimal hsub hcl ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
    refine ⟨q, ⟨q, ?_, rfl⟩, ?_⟩
    · exact_mod_cast (ht.trans hq1.le)
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  have Kc_zero : (0 : Fin k → ℝ) ∈ Kc :=
    subset_closure ⟨0, ⟨0, ccone_zero, 0, ccone_zero, by simp⟩, rho_zero⟩
  have Kc_conv : Convex ℝ Kc := by
    intro x hx y hy a b ha hb _
    exact Kc_add _ (Kc_smul a ha x hx) _ (Kc_smul b hb y hy)
  -- a rational basis of the span, taken from the vectors themselves, with dual forms
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℚ (io '' (A ∪ B))
  have hbfin : b.Finite := hli.setFinite
  have : Fintype b := hbfin.fintype
  have hφ : ∀ i : b, ∃ φ : (Fin k → ℚ) →ₗ[ℚ] ℚ,
      ∀ j : b, φ (j : Fin k → ℚ) = if i = j then 1 else 0 := by
    intro i
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Module.Basis.span hli).coord i)
    refine ⟨φ, fun j => ?_⟩
    have h1 : ((Module.Basis.span hli) j : Fin k → ℚ) = j :=
      congrArg Subtype.val (Module.Basis.span_apply hli j)
    have h2 := congrArg (fun L => L ((Module.Basis.span hli) j)) hφ
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self] at h2
    rw [h1] at h2
    rw [h2, Finsupp.single_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  choose φ hφ using hφ
  have hrepr : ∀ e ∈ Submodule.span ℚ b, e = ∑ i : b, φ i e • (i : Fin k → ℚ) := by
    intro e he
    let L : (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ) := ∑ i : b, (φ i).smulRight (i : Fin k → ℚ)
    have hE : Set.EqOn (LinearMap.id : (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ)) L b := by
      intro j hj
      simp only [L, LinearMap.id_coe, id_eq, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.smulRight_apply]
      rw [Finset.sum_eq_single (⟨j, hj⟩ : b)]
      · rw [hφ ⟨j, hj⟩ ⟨j, hj⟩]; simp
      · intro i _ hne
        have := hφ i ⟨j, hj⟩
        simp only at this
        rw [this, if_neg hne, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have := LinearMap.eqOn_span (f := LinearMap.id) (g := L) hE he
    simpa [L] using this
  -- real versions of the dual forms
  set Φ : b → (Fin k → ℝ) → ℝ :=
    fun i x => ∑ j, x j * ((φ i (fun j' => if j = j' then 1 else 0) : ℚ) : ℝ) with hΦ
  have hΦrho : ∀ (i : b) (v : Fin k → ℚ), Φ i (rho v) = ((φ i v : ℚ) : ℝ) := by
    intro i v
    rw [LinearMap.pi_apply_eq_sum_univ (φ i) v]
    simp [hΦ, rho]
  have hΦcont : ∀ i : b, Continuous (Φ i) := by
    intro i
    simp only [hΦ]
    fun_prop
  -- the test vector
  set sg : b → ℚ := fun i => if (i : Fin k → ℚ) ∈ io '' A then 1 else -1 with hsg
  set w0 : Fin k → ℚ := ∑ i : b, sg i • (i : Fin k → ℚ) with hw0
  have hbA : ∀ i : b, (i : Fin k → ℚ) ∈ io '' A → (i : Fin k → ℚ) ∈ PCone A := by
    rintro i ⟨a, ha, h⟩
    rw [← h]; exact io_mem_pcone ha
  have hbB : ∀ i : b, (i : Fin k → ℚ) ∉ io '' A → (i : Fin k → ℚ) ∈ PCone B := by
    intro i hi
    obtain ⟨a, ha, h⟩ := hbS i.2
    rcases ha with ha | ha
    · exact absurd ⟨a, ha, h⟩ hi
    · rw [← h]; exact io_mem_pcone ha
  have hw0U : w0 ∈ Submodule.span ℚ b :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span i.2)
  have hK0U : ∀ z ∈ K0, z ∈ Submodule.span ℚ b := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [hspan]
    exact Submodule.sub_mem _
      (ccone_span (Set.image_mono Set.subset_union_left) hx)
      (ccone_span (Set.image_mono Set.subset_union_right) hy)
  obtain ⟨a0, ha0⟩ := neA
  have hbne : Nonempty b := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hb0 : b = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hemp.elim ⟨x, hx⟩
    have : io a0 ∈ Submodule.span ℚ b := by
      rw [hspan]; exact Submodule.subset_span ⟨a0, Or.inl ha0, rfl⟩
    rw [hb0, Submodule.span_empty, Submodule.mem_bot] at this
    exact pcone_ne_zero hA0 (io_mem_pcone ha0) this
  have hnot : -rho w0 ∉ Kc := by
    intro hmem
    have hopen : IsOpen {x : Fin k → ℝ | ∀ i : b, |Φ i (x + rho w0)| < 1} := by
      have : {x : Fin k → ℝ | ∀ i : b, |Φ i (x + rho w0)| < 1}
          = ⋂ i : b, {x : Fin k → ℝ | |Φ i (x + rho w0)| < 1} := by
        ext x; simp
      rw [this]
      refine isOpen_iInter_of_finite fun i => ?_
      exact isOpen_lt ((hΦcont i).comp (continuous_id.add continuous_const)).abs continuous_const
    have hin : -rho w0 ∈ {x : Fin k → ℝ | ∀ i : b, |Φ i (x + rho w0)| < 1} := by
      intro i
      simp [hΦ]
    obtain ⟨c, hcO, z, hz, rfl⟩ := mem_closure_iff.1 hmem _ hopen hin
    obtain ⟨x, hx, y, hy, hzxy⟩ := hz
    set e : Fin k → ℚ := z + w0 with he
    have heU : e ∈ Submodule.span ℚ b := Submodule.add_mem _ (hK0U z ⟨x, hx, y, hy, hzxy⟩) hw0U
    have ht : ∀ i : b, |φ i e| < 1 := by
      intro i
      have := hcO i
      rw [← rho_add, hΦrho] at this
      exact_mod_cast this
    have hsum := hrepr e heU
    set X : Fin k → ℚ :=
      x + ∑ i : b, (if (i : Fin k → ℚ) ∈ io '' A then 1 - φ i e else 0) • (i : Fin k → ℚ) with hX
    set Y : Fin k → ℚ :=
      y + ∑ i : b, (if (i : Fin k → ℚ) ∈ io '' A then 0 else 1 + φ i e) • (i : Fin k → ℚ) with hY
    have hXY : X = Y := by
      have h0 : z + w0 - ∑ i : b, φ i e • (i : Fin k → ℚ) = 0 := by rw [← hsum]; simp [he]
      have h1 : X - Y = z + w0 - ∑ i : b, φ i e • (i : Fin k → ℚ) := by
        rw [hX, hY, hzxy, hw0]
        have : ∀ i : b, (if (i : Fin k → ℚ) ∈ io '' A then 1 - φ i e else 0) • (i : Fin k → ℚ)
            - (if (i : Fin k → ℚ) ∈ io '' A then 0 else 1 + φ i e) • (i : Fin k → ℚ)
            = sg i • (i : Fin k → ℚ) - φ i e • (i : Fin k → ℚ) := by
          intro i
          simp only [hsg]
          split_ifs <;> module
        calc x + ∑ i : b, (if (i : Fin k → ℚ) ∈ io '' A then 1 - φ i e else 0) • (i : Fin k → ℚ)
              - (y + ∑ i : b, (if (i : Fin k → ℚ) ∈ io '' A then 0 else 1 + φ i e)
                • (i : Fin k → ℚ))
            = x - y + ∑ i : b, ((if (i : Fin k → ℚ) ∈ io '' A then 1 - φ i e else 0)
                • (i : Fin k → ℚ)
              - (if (i : Fin k → ℚ) ∈ io '' A then 0 else 1 + φ i e) • (i : Fin k → ℚ)) := by
              rw [Finset.sum_sub_distrib]; abel
          _ = x - y + ∑ i : b, sg i • (i : Fin k → ℚ) - ∑ i : b, φ i e • (i : Fin k → ℚ) := by
              rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib]; abel
      exact sub_eq_zero.1 (h1.trans h0)
    have hXterm : ∀ i : b, (if (i : Fin k → ℚ) ∈ io '' A then 1 - φ i e else 0)
        • (i : Fin k → ℚ) ∈ CCone A := by
      intro i
      split_ifs with hi
      · exact Or.inr (pcone_smul hA (hbA i hi) (by linarith [(abs_lt.1 (ht i)).2]))
      · left; simp
    have hYterm : ∀ i : b, (if (i : Fin k → ℚ) ∈ io '' A then 0 else 1 + φ i e)
        • (i : Fin k → ℚ) ∈ CCone B := by
      intro i
      split_ifs with hi
      · left; simp
      · exact Or.inr (pcone_smul hB (hbB i hi) (by linarith [(abs_lt.1 (ht i)).1]))
    have hXC : X ∈ CCone A :=
      ccone_add hA hx (Finset.sum_induction _ (· ∈ CCone A) (fun _ _ => ccone_add hA) ccone_zero
        fun i _ => hXterm i)
    have hYC : Y ∈ CCone B :=
      ccone_add hB hy (Finset.sum_induction _ (· ∈ CCone B) (fun _ _ => ccone_add hB) ccone_zero
        fun i _ => hYterm i)
    obtain ⟨i0⟩ := hbne
    by_cases hi0 : (i0 : Fin k → ℚ) ∈ io '' A
    · have hXP : X ∈ PCone A := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun i : b => (if (i : Fin k → ℚ) ∈ io '' A then 1 - φ i e else 0) • (i : Fin k → ℚ))
          (Finset.mem_univ i0)
        rw [hX, ← hsplit, if_pos hi0]
        have h1 : (1 - φ i0 e) • (i0 : Fin k → ℚ) ∈ PCone A :=
          pcone_smul hA (hbA i0 hi0) (by linarith [(abs_lt.1 (ht i0)).2])
        have h2 := pcone_ccone_add hA h1 (ccone_add hA hx
          (Finset.sum_induction _ (· ∈ CCone A) (fun _ _ => ccone_add hA) ccone_zero
            fun i (_ : i ∈ Finset.univ.erase i0) => hXterm i))
        convert h2 using 1
        abel
      rcases hYC with h | h
      · exact pcone_ne_zero hA0 hXP (hXY.trans h)
      · exact pcone_disjoint hA hB hdis hXP (hXY ▸ h)
    · have hYP : Y ∈ PCone B := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun i : b => (if (i : Fin k → ℚ) ∈ io '' A then 0 else 1 + φ i e) • (i : Fin k → ℚ))
          (Finset.mem_univ i0)
        rw [hY, ← hsplit, if_neg hi0]
        have h1 : (1 + φ i0 e) • (i0 : Fin k → ℚ) ∈ PCone B :=
          pcone_smul hB (hbB i0 hi0) (by linarith [(abs_lt.1 (ht i0)).1])
        have h2 := pcone_ccone_add hB h1 (ccone_add hB hy
          (Finset.sum_induction _ (· ∈ CCone B) (fun _ _ => ccone_add hB) ccone_zero
            fun i (_ : i ∈ Finset.univ.erase i0) => hYterm i))
        convert h2 using 1
        abel
      rcases hXC with h | h
      · exact pcone_ne_zero hB0 hYP (hXY.symm.trans h)
      · exact pcone_disjoint hA hB hdis h (hXY ▸ hYP)
  -- separation
  obtain ⟨f, u, hfu, hfK⟩ := geometric_hahn_banach_point_closed Kc_conv isClosed_closure hnot
  have hu : u < 0 := by simpa using hfK 0 Kc_zero
  have hfnn : ∀ x ∈ Kc, 0 ≤ f x := by
    intro x hx
    by_contra hneg
    rw [not_le] at hneg
    have h1 := hfK ((u / f x) • x) (Kc_smul _ (div_nonneg_of_nonpos hu.le hneg.le) x hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at h1
    exact lt_irrefl _ h1
  set g : Fin k → ℝ := fun j => -f (fun j' => if j = j' then 1 else 0) with hg
  have hgv : ∀ w : Fin k → ℕ, gv g w = -f (rho (io w)) := by
    intro w
    have := LinearMap.pi_apply_eq_sum_univ (f : (Fin k → ℝ) →ₗ[ℝ] ℝ) (rho (io w))
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this, gv, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hg, rho, io]
    push_cast
    ring
  have hmemA : ∀ a ∈ A, rho (io a) ∈ Kc := fun a ha =>
    subset_closure ⟨io a, ⟨io a, Or.inr (io_mem_pcone ha), 0, ccone_zero, by simp⟩, rfl⟩
  have hmemB : ∀ a ∈ B, -rho (io a) ∈ Kc := fun a ha =>
    subset_closure ⟨-io a, ⟨0, ccone_zero, io a, Or.inr (io_mem_pcone ha), by simp⟩,
      by funext j; simp [rho]⟩
  refine ⟨g, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · rw [hgv]; linarith [hfnn _ (hmemA a ha)]
  · rw [hgv]
    have := hfnn _ (hmemB a ha)
    rw [map_neg] at this
    exact this
  · by_contra hall
    push Not at hall
    have hzero : ∀ i : b, f (rho (i : Fin k → ℚ)) = 0 := by
      intro i
      obtain ⟨w, hw, h⟩ := hbS i.2
      have := hall w hw
      rw [hgv, h] at this
      linarith
    have hfw0 : f (rho w0) = 0 := by
      have : rho w0 = ∑ i : b, (sg i : ℝ) • rho (i : Fin k → ℚ) := by
        funext j
        simp [hw0, rho, Finset.sum_apply]
      rw [this, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, hzero i, smul_zero]
    rw [map_neg, hfw0] at hfu
    linarith

/-! ### Separation by a lexicographic family of forms, by induction on the rational span -/

/-- The values at a vector of naturals of the forms with coefficient rows `f i`. -/
def vals {k m : ℕ} (f : Fin m → Fin k → ℝ) (w : Fin k → ℕ) : Fin m → ℝ := fun i => gv (f i) w

theorem sep {k : ℕ} : ∀ (n : ℕ) (A B : Set (Fin k → ℕ)), (∀ a ∈ A, a ≠ 0) → (∀ a ∈ B, a ≠ 0) →
    (∀ a ∈ A, ∀ a' ∈ A, a + a' ∈ A) → (∀ a ∈ B, ∀ a' ∈ B, a + a' ∈ B) → Disjoint A B →
    Module.finrank ℚ (Submodule.span ℚ (io '' (A ∪ B))) ≤ n →
    ∃ (m : ℕ) (f : Fin m → Fin k → ℝ), m ≤ n ∧
      (((∀ a ∈ A, toLex (vals f a) < 0) ∧ ∀ b ∈ B, ¬ toLex (vals f b) < 0) ∨
       ((∀ a ∈ A, toLex (vals f a) ≤ 0) ∧ ∀ b ∈ B, ¬ toLex (vals f b) ≤ 0)) := by
  intro n
  induction n with
  | zero =>
    intro A B hA0 hB0 hA hB hdis hrank
    have hbot : Submodule.span ℚ (io '' (A ∪ B)) = ⊥ :=
      Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hrank)
    have hAe : ∀ a ∈ A, False := by
      intro a ha
      have : io a ∈ Submodule.span ℚ (io '' (A ∪ B)) :=
        Submodule.subset_span ⟨a, Or.inl ha, rfl⟩
      rw [hbot, Submodule.mem_bot] at this
      exact pcone_ne_zero hA0 (io_mem_pcone ha) this
    have hBe : ∀ a ∈ B, False := by
      intro a ha
      have : io a ∈ Submodule.span ℚ (io '' (A ∪ B)) :=
        Submodule.subset_span ⟨a, Or.inr ha, rfl⟩
      rw [hbot, Submodule.mem_bot] at this
      exact pcone_ne_zero hB0 (io_mem_pcone ha) this
    exact ⟨0, fun i => i.elim0, le_refl _,
      Or.inl ⟨fun a ha => (hAe a ha).elim, fun b hb => (hBe b hb).elim⟩⟩
  | succ n ih =>
    intro A B hA0 hB0 hA hB hdis hrank
    by_cases neA : A.Nonempty
    swap
    · refine ⟨0, fun i => i.elim0, Nat.zero_le _,
        Or.inl ⟨fun a ha => (neA ⟨a, ha⟩).elim, fun b _ h => ?_⟩⟩
      obtain ⟨i, _⟩ := (lex_lt_iff _).1 h
      exact i.elim0
    by_cases neB : B.Nonempty
    swap
    · refine ⟨0, fun i => i.elim0, Nat.zero_le _,
        Or.inr ⟨fun a _ => ?_, fun b hb => (neB ⟨b, hb⟩).elim⟩⟩
      rw [lex_le_iff]
      right
      exact Subsingleton.elim _ _
    obtain ⟨g, hgA, hgB, w, hw, hgw⟩ := key A B hA0 hB0 hA hB hdis neA
    have hrank' : Module.finrank ℚ (Submodule.span ℚ
        (io '' ({a ∈ A | gv g a = 0} ∪ {a ∈ B | gv g a = 0}))) ≤ n := by
      let G : (Fin k → ℚ) →ₗ[ℚ] ℝ :=
        { toFun := fun v => ∑ j, g j * (v j : ℝ)
          map_add' := by
            intro v v'
            simp [mul_add, Finset.sum_add_distrib]
          map_smul' := by
            intro q v
            simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, RingHom.id_apply, Rat.smul_def,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring }
      have hG : ∀ a : Fin k → ℕ, G (io a) = gv g a := by
        intro a
        simp [G, io, gv]
      have hle : Submodule.span ℚ (io '' ({a ∈ A | gv g a = 0} ∪ {a ∈ B | gv g a = 0}))
          ≤ Submodule.span ℚ (io '' (A ∪ B)) ⊓ LinearMap.ker G := by
        rw [Submodule.span_le]
        rintro _ ⟨a, ha, rfl⟩
        refine ⟨Submodule.subset_span ⟨a, ?_, rfl⟩, ?_⟩
        · rcases ha with ha | ha
          · exact Or.inl ha.1
          · exact Or.inr ha.1
        · rw [SetLike.mem_coe, LinearMap.mem_ker, hG]
          rcases ha with ha | ha
          · exact ha.2
          · exact ha.2
      have hlt : Submodule.span ℚ (io '' (A ∪ B)) ⊓ LinearMap.ker G
          < Submodule.span ℚ (io '' (A ∪ B)) := by
        refine lt_of_le_of_ne inf_le_left fun heq => hgw ?_
        have hmem : io w ∈ Submodule.span ℚ (io '' (A ∪ B)) :=
          Submodule.subset_span ⟨w, hw, rfl⟩
        rw [← heq] at hmem
        have := hmem.2
        rw [SetLike.mem_coe, LinearMap.mem_ker, hG] at this
        exact this
      have h1 := Submodule.finrank_mono hle
      have h2 := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    obtain ⟨m, f, hm, hcase⟩ := ih {a ∈ A | gv g a = 0} {a ∈ B | gv g a = 0}
      (fun a ha => hA0 a ha.1) (fun a ha => hB0 a ha.1)
      (fun a ha a' ha' => ⟨hA a ha.1 a' ha'.1, by rw [gv_add, ha.2, ha'.2, add_zero]⟩)
      (fun a ha a' ha' => ⟨hB a ha.1 a' ha'.1, by rw [gv_add, ha.2, ha'.2, add_zero]⟩)
      (hdis.mono (fun a ha => ha.1) (fun a ha => ha.1)) hrank'
    refine ⟨m + 1, Fin.cons g f, Nat.succ_le_succ hm, ?_⟩
    have hv : ∀ w, vals (Fin.cons g f : Fin (m + 1) → Fin k → ℝ) w
        = Fin.cons (gv g w) (vals f w) := by
      intro w
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · rw [hv, lex_cons_lt]
        rcases (hgA a ha).lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, h1 a ⟨ha, h⟩⟩
      · rw [hv, lex_cons_lt]
        rintro (h | ⟨h0, h⟩)
        · exact absurd (hgB b hb) (not_le.2 h)
        · exact h2 b ⟨hb, h0⟩ h
    · right
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · rw [hv, lex_cons_le]
        rcases (hgA a ha).lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, h1 a ⟨ha, h⟩⟩
      · rw [hv, lex_cons_le]
        rintro (h | ⟨h0, h⟩)
        · exact absurd (hgB b hb) (not_le.2 h)
        · exact h2 b ⟨hb, h0⟩ h

/-- Every lower set of a seesaw total preorder is a lexicographic half-space. -/
theorem cut_of_seesaw {k : ℕ} (r : NZ k → NZ k → Prop) (h : Seesaw r) (c : NZ k) :
    IsLexCut {x | r x c} := by
  obtain ⟨htot, htr, hsee⟩ := h
  have hcomm : ∀ x y : NZ k, add y x = add x y := fun x y => Subtype.ext (add_comm _ _)
  set A : Set (Fin k → ℕ) := Subtype.val '' {x : NZ k | r x c} with hAdef
  set B : Set (Fin k → ℕ) := Subtype.val '' {x : NZ k | ¬ r x c} with hBdef
  have hA0 : ∀ a ∈ A, a ≠ 0 := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hB0 : ∀ a ∈ B, a ≠ 0 := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∈ A := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨add x y, ?_, rfl⟩
    rcases htot x y with hxy | hyx
    · exact htr _ _ _ (hsee x y hxy).2 hy
    · have e : add y x = add x y := hcomm x y
      exact e ▸ htr _ _ _ (hsee y x hyx).2 hx
  have hB : ∀ a ∈ B, ∀ a' ∈ B, a + a' ∈ B := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨add x y, fun hsum => ?_, rfl⟩
    rcases htot x y with hxy | hyx
    · exact hx (htr _ _ _ (hsee x y hxy).1 hsum)
    · have e : add y x = add x y := hcomm x y
      have h3 : r y (add x y) := e ▸ (hsee y x hyx).1
      exact hy (htr _ _ _ h3 hsum)
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact hy (Subtype.ext hxy ▸ hx)
  obtain ⟨m, f, hm, hcase⟩ := sep _ A B hA0 hB0 hA hB hdis (le_refl _)
  have hmk : m ≤ k := by
    have h1 := Submodule.finrank_le (Submodule.span ℚ (io '' (A ∪ B)))
    rw [Module.finrank_fin_fun] at h1
    exact hm.trans h1
  refine ⟨m, f, hmk, ?_⟩
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    ext x
    constructor
    · intro hx; exact h1 x.1 ⟨x, hx, rfl⟩
    · intro hx
      by_contra hn
      exact h2 x.1 ⟨x, hn, rfl⟩ hx
  · right
    ext x
    constructor
    · intro hx; exact h1 x.1 ⟨x, hx, rfl⟩
    · intro hx
      by_contra hn
      exact h2 x.1 ⟨x, hn, rfl⟩ hx

/-- Part 2: the classification. -/
theorem part2 (k : ℕ) (r : NZ k → NZ k → Prop) : Seesaw r ↔
    ∃ F : Set (Set (NZ k)), (∀ D ∈ F, IsLexCut D) ∧
      (∀ D ∈ F, ∀ D' ∈ F, D ⊆ D' ∨ D' ⊆ D) ∧
      ∀ a b, r a b ↔ ∀ D ∈ F, b ∈ D → a ∈ D := by
  constructor
  · intro h
    refine ⟨Set.range fun c : NZ k => {x | r x c}, ?_, ?_, fun a b => ⟨?_, ?_⟩⟩
    · rintro _ ⟨c, rfl⟩
      exact cut_of_seesaw r h c
    · rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
      rcases h.1 c c' with hcc | hcc
      · exact Or.inl fun x hx => h.2.1 _ _ _ hx hcc
      · exact Or.inr fun x hx => h.2.1 _ _ _ hx hcc
    · rintro hab _ ⟨c, rfl⟩ hbc
      exact h.2.1 _ _ _ hab hbc
    · intro hall
      exact hall _ ⟨b, rfl⟩ ((h.1 b b).elim id id)
  · rintro ⟨F, hF, hch, hr⟩
    exact seesaw_of_family r F hF hch hr

/-! ### Part 3: comparing normalized vectors lexicographically -/

/-- A nonzero vector divided by the sum of its entries. -/
def nrm {k : ℕ} (a : NZ k) : Fin k → ℚ := fun i => (a.1 i : ℚ) / ∑ j, (a.1 j : ℚ)

theorem ssum_pos {k : ℕ} (a : NZ k) : 0 < ∑ j, (a.1 j : ℚ) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 a.2
  refine Finset.sum_pos' (fun i _ => Nat.cast_nonneg _) ⟨j, Finset.mem_univ j, ?_⟩
  have : a.1 j ≠ 0 := hj
  exact_mod_cast Nat.pos_of_ne_zero this

theorem lex_smul_nonneg {m : ℕ} (d : Fin m → ℚ) (c : ℚ) (hc : 0 < c) (h : 0 ≤ toLex d) :
    0 ≤ toLex (c • d) := by
  rcases h.eq_or_lt with h | h
  · have hd : d = 0 := h.symm
    rw [hd, smul_zero]
    exact le_refl _
  · obtain ⟨i, hi, hlt⟩ := h
    refine le_of_lt ⟨i, fun j hj => ?_, ?_⟩
    · have h' : (0 : ℚ) = d j := hi j hj
      show (0 : ℚ) = c * d j
      rw [← h', mul_zero]
    · show (0 : ℚ) < c * d i
      exact mul_pos hc hlt

theorem part3 (k : ℕ) : ∃ r : NZ k → NZ k → Prop, Seesaw r ∧
    ∀ a b, (r a b ∧ r b a) ↔ ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p • a.1 = q • b.1 := by
  refine ⟨fun a b => toLex (nrm a) ≤ toLex (nrm b),
    ⟨fun a b => le_total _ _, fun a b c => le_trans, fun a b hab => ?_⟩, fun a b => ⟨?_, ?_⟩⟩
  · have ha := ssum_pos a
    have hb := ssum_pos b
    set sa := ∑ j, (a.1 j : ℚ) with hsa
    set sb := ∑ j, (b.1 j : ℚ) with hsb
    have hsum : ∑ j, ((add a b).1 j : ℚ) = sa + sb := by
      simp [add, Finset.sum_add_distrib, hsa, hsb]
    have hd : 0 ≤ toLex (nrm b - nrm a) := sub_nonneg.2 hab
    have e1 : nrm (add a b) = nrm a + (sb / (sa + sb)) • (nrm b - nrm a) := by
      funext i
      simp only [nrm, hsum, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← hsa, ← hsb]
      simp only [add, Pi.add_apply, Nat.cast_add]
      field_simp
      ring
    have e2 : nrm (add a b) = nrm b - (sa / (sa + sb)) • (nrm b - nrm a) := by
      funext i
      simp only [nrm, hsum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hsa, ← hsb]
      simp only [add, Pi.add_apply, Nat.cast_add]
      field_simp
      ring
    constructor
    · show toLex (nrm a) ≤ toLex (nrm (add a b))
      rw [e1]
      exact le_add_of_nonneg_right (lex_smul_nonneg _ _ (by positivity) hd)
    · show toLex (nrm (add a b)) ≤ toLex (nrm b)
      rw [e2]
      exact sub_le_self _ (lex_smul_nonneg _ _ (by positivity) hd)
  · rintro ⟨h1, h2⟩
    have he' : toLex (nrm a) = toLex (nrm b) := le_antisymm h1 h2
    have he : nrm a = nrm b := he'
    have ha := ssum_pos a
    have hb := ssum_pos b
    have hna : 0 < ∑ j, a.1 j := by exact_mod_cast ha
    have hnb : 0 < ∑ j, b.1 j := by exact_mod_cast hb
    refine ⟨∑ j, b.1 j, ∑ j, a.1 j, hnb, hna, funext fun i => ?_⟩
    have := congrFun he i
    simp only [nrm] at this
    rw [div_eq_div_iff ha.ne' hb.ne'] at this
    have h3 : ((∑ j, b.1 j : ℕ) : ℚ) * (a.1 i : ℚ) = ((∑ j, a.1 j : ℕ) : ℚ) * (b.1 i : ℚ) := by
      push_cast
      linarith
    simp only [Pi.smul_apply, smul_eq_mul]
    exact_mod_cast h3
  · rintro ⟨p, q, hp, hq, h⟩
    have ha := ssum_pos a
    have hb := ssum_pos b
    have h1 : ∀ i, (p : ℚ) * (a.1 i : ℚ) = (q : ℚ) * (b.1 i : ℚ) := by
      intro i
      have := congrFun h i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact_mod_cast this
    have h2 : (p : ℚ) * ∑ j, (a.1 j : ℚ) = (q : ℚ) * ∑ j, (b.1 j : ℚ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => h1 j
    have hp' : (0 : ℚ) < p := by exact_mod_cast hp
    have hq' : (0 : ℚ) < q := by exact_mod_cast hq
    have he : nrm a = nrm b := by
      funext i
      simp only [nrm]
      rw [div_eq_div_iff ha.ne' hb.ne']
      have h3 : ((p : ℚ) * q) * ((a.1 i : ℚ) * ∑ j, (b.1 j : ℚ))
          = ((p : ℚ) * q) * ((b.1 i : ℚ) * ∑ j, (a.1 j : ℚ)) := by
        linear_combination ((q : ℚ) * ∑ j, (b.1 j : ℚ)) * h1 i - ((q : ℚ) * (b.1 i : ℚ)) * h2
      exact mul_left_cancel₀ (mul_pos hp' hq').ne' h3
    exact ⟨le_of_eq (congrArg toLex he), le_of_eq (congrArg toLex he.symm)⟩

end OMA.P269366

theorem OMA.solution : type_of% @OMA.S_mo_269366_c2.main :=
  ⟨fun k hk => OMA.P269366.part1 k hk, OMA.P269366.part2, OMA.P269366.part3⟩
