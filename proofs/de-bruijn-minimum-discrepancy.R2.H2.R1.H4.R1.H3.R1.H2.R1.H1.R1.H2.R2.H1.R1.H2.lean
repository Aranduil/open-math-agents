import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R2_H1_R1

open scoped Fin.CommRing

namespace DeBruijnOddPacking

/-!
# Anti-palindromic Hamiltonian involution decomposition for odd `k` with `gcd(k, 210) = 1`

An anti-palindromic directed Hamiltonian cycle `π` on `Fin k` (`π(k - t) = -π(t)`) corresponds
to an involution `σ : Fin k → Fin k` whose composition `F x = -σ x` is a single `k`-cycle.
The step from `x` to `F x` is `step σ x = -(x + σ x)`.

We prove by strong induction on `k` (odd, `k ≥ 11`, `gcd(k, 210) = 1`) that `Fin k` admits
a `StepDecomp` covering `S_k = {4, 5, ..., (k - 1)/2}`, then pack the resulting `m = (k - 7)/2`
cycles into the `2 k m`-word `w(2 k j + 2 t) = π_j(t)`, `w(2 k j + 2 t + 1) = -π_j(t)`.
-/

private lemma exists_mod_inv {a m : ℕ} (hcop : Nat.Coprime a m) (hm : 1 < m) :
    ∃ u : ℕ, (a * u) % m = 1 := by
  have hg : (1 : ℤ) = (a : ℤ) * Nat.gcdA a m + (m : ℤ) * Nat.gcdB a m := by
    have := Nat.gcd_eq_gcd_ab a m
    rw [hcop.gcd_eq_one] at this; exact_mod_cast this
  let u := (Nat.gcdA a m % (m : ℤ)).toNat
  refine ⟨u, ?_⟩
  have hm0 : (0 : ℤ) < (m : ℤ) := by omega
  have hu_nonneg : 0 ≤ Nat.gcdA a m % (m : ℤ) := Int.emod_nonneg _ (ne_of_gt hm0)
  have hu_eq : (u : ℤ) = Nat.gcdA a m % (m : ℤ) := Int.toNat_of_nonneg hu_nonneg
  have hmodZ : ((a * u : ℕ) : ℤ) % (m : ℤ) = 1 := by
    rw [Nat.cast_mul, hu_eq, Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
      show (a : ℤ) * Nat.gcdA a m = 1 - (m : ℤ) * Nat.gcdB a m by linarith,
      sub_eq_add_neg, show -(m * Nat.gcdB a m) = (-Nat.gcdB a m) * m by ring,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  exact_mod_cast hmodZ

private lemma fin_val_neg_of_ne_zero {k : ℕ} [NeZero k] (s : Fin k) (hs : s.val ≠ 0) :
    (-s).val = k - s.val := by
  have hadd : (s + (-s)).val = 0 := by rw [add_neg_cancel]; simp
  rw [Fin.val_add] at hadd
  have hlt1 : s.val < k := s.isLt
  have hlt2 : (-s).val < k := (-s).isLt
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hadd
  have hq1 : q = 1 := by
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq; omega
    · by_cases hq2 : 2 ≤ q
      · nlinarith
      · omega
  rw [hq1, mul_one] at hq; omega

private lemma fin_two_mul_inv2 {k : ℕ} [NeZero k] (hodd : k % 2 = 1) (hk : 1 < k) :
    (2 : Fin k) * (((k + 1) / 2 : ℕ) : Fin k) = 1 := by
  have h2 : (2 : Fin k) = ((2 : ℕ) : Fin k) := rfl
  have h1 : (1 : Fin k) = ((1 : ℕ) : Fin k) := rfl
  rw [h2, h1, ← Nat.cast_mul]
  apply Fin.ext
  simp only [Fin.val_natCast, show 2 * ((k + 1) / 2) = k + 1 by omega, Nat.add_mod_left]

private def step {k : ℕ} [NeZero k] (σ : Fin k → Fin k) (x : Fin k) : Fin k := -(x + σ x)

private structure APCycle (k : ℕ) [NeZero k] where
  σ : Fin k → Fin k
  inv : ∀ x, σ (σ x) = x
  ham : ∀ x, ∃ t : Fin k, (fun y => -σ y)^[t.val] 0 = x

private lemma neg_comp_inv_bijective {k : ℕ} [NeZero k] (σ : Fin k → Fin k)
    (hinv : ∀ x, σ (σ x) = x) : Function.Bijective (fun y => -σ y) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y => σ (-y), ?_, ?_⟩
  · intro y; simp [hinv]
  · intro y; simp [hinv]

/-- Any injective self-map of `Fin k` that is transitive from some basepoint `x₀`
    visits every element from `0` in fewer than `k` steps. -/
private lemma ham_of_transitive {k : ℕ} [NeZero k] (F : Fin k → Fin k)
    (hinj : Function.Injective F) (x₀ : Fin k) (htrans : ∀ x, ∃ t : ℕ, F^[t] x₀ = x) :
    ∀ x, ∃ t : Fin k, F^[t.val] 0 = x := by
  have hk : 0 < k := NeZero.pos k
  -- First show `∃ n, 0 < n ∧ F^[n] x₀ = x₀` with minimal `N`, and prove `N = k`.
  have hex : ∃ n, 0 < n ∧ F^[n] x₀ = x₀ := by
    have hcard : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (k + 1) => F^[i.val] x₀) hcard
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · refine ⟨b.val - a.val, by omega, ?_⟩
      have h1 : F^[a.val] (F^[b.val - a.val] x₀) = F^[a.val] x₀ := by
        rw [← Function.iterate_add_apply, show a.val + (b.val - a.val) = b.val by omega]
        exact heq.symm
      exact hinj.iterate a.val h1
    · refine ⟨a.val - b.val, by omega, ?_⟩
      have h1 : F^[b.val] (F^[a.val - b.val] x₀) = F^[b.val] x₀ := by
        rw [← Function.iterate_add_apply, show b.val + (a.val - b.val) = a.val by omega]
        exact heq
      exact hinj.iterate b.val h1
  let N := Nat.find hex
  have hN_pos : 0 < N := (Nat.find_spec hex).1
  have hN_fix : F^[N] x₀ = x₀ := (Nat.find_spec hex).2
  have hN_mod : ∀ t : ℕ, F^[t] x₀ = F^[t % N] x₀ := by
    intro t
    have hmul : ∀ m : ℕ, F^[m * N] x₀ = x₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hN_fix, ih]
    conv_lhs => rw [← Nat.div_add_mod t N, mul_comm, add_comm, Function.iterate_add_apply, hmul]
  have hN_ge : k ≤ N := by
    have hsurj : (Finset.range N).image (fun t => F^[t] x₀) = Finset.univ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
      obtain ⟨t, rfl⟩ := htrans y
      exact ⟨t % N, Nat.mod_lt t hN_pos, (hN_mod t).symm⟩
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = ((Finset.range N).image (fun t => F^[t] x₀)).card := by rw [hsurj]
      _ ≤ (Finset.range N).card := Finset.card_image_le
      _ = N := Finset.card_range N
  have hN_le : N ≤ k := by
    by_contra hlt
    push_neg at hlt
    have hcard : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (k + 1) => F^[i.val] x₀) hcard
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h1 | h2
    · have hfix : F^[b.val - a.val] x₀ = x₀ := by
        apply hinj.iterate a.val
        rw [← Function.iterate_add_apply, show a.val + (b.val - a.val) = b.val by omega]
        exact heq.symm
      have := Nat.find_min' hex ⟨by omega, hfix⟩
      omega
    · have hfix : F^[a.val - b.val] x₀ = x₀ := by
        apply hinj.iterate b.val
        rw [← Function.iterate_add_apply, show b.val + (a.val - b.val) = a.val by omega]
        exact heq
      have := Nat.find_min' hex ⟨by omega, hfix⟩
      omega
  have hNk : N = k := le_antisymm hN_le hN_ge
  have hk_mod : ∀ t : ℕ, F^[t] x₀ = F^[t % k] x₀ := by
    intro t; rw [hN_mod t, hNk]
  obtain ⟨t₀, ht₀⟩ := htrans 0
  intro x
  obtain ⟨t₁, ht₁⟩ := htrans x
  let d := (t₁ % k + k - t₀ % k) % k
  refine ⟨⟨d, Nat.mod_lt _ hk⟩, ?_⟩
  have h0 : F^[t₀ % k] x₀ = 0 := by rw [← hk_mod, ht₀]
  have h1 : F^[t₁ % k] x₀ = x := by rw [← hk_mod, ht₁]
  rw [← h0, ← Function.iterate_add_apply]
  have hmod : (d + t₀ % k) % k = t₁ % k := by
    have hlt0 : t₀ % k < k := Nat.mod_lt _ hk
    have hlt1 : t₁ % k < k := Nat.mod_lt _ hk
    dsimp [d]
    rw [Nat.mod_add_mod, show t₁ % k + k - t₀ % k + t₀ % k = t₁ % k + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
  rw [hk_mod, hmod, h1]

/-- Key properties of an `APCycle`: its orbit from `0` is bijective on `Fin k`,
    returns to `0` after `k` steps, and is anti-palindromic `π(k - t) = -π(t)`. -/
private lemma APCycle.orbit_bijective {k : ℕ} [NeZero k] (C : APCycle k) :
    Function.Bijective (fun t : Fin k => (fun y => -C.σ y)^[t.val] 0) :=
  (Finite.injective_iff_surjective.mpr C.ham) |> fun hinj => ⟨hinj, C.ham⟩

private lemma APCycle.orbit_period {k : ℕ} [NeZero k] (C : APCycle k) :
    (fun y => -C.σ y)^[k] 0 = 0 := by
  let F := fun y : Fin k => -C.σ y
  have hFbij := neg_comp_inv_bijective C.σ C.inv
  have hπinj := C.orbit_bijective.1
  obtain ⟨t, ht⟩ := C.ham (F^[k] 0)
  by_cases ht0 : t.val = 0
  · rw [ht0] at ht; exact ht.symm
  · exfalso
    have hk : 0 < k := NeZero.pos k
    have h1 : F (F^[t.val - 1] 0) = F (F^[k - 1] 0) := by
      rw [← Function.iterate_succ_apply' F (t.val - 1), show (t.val - 1).succ = t.val by omega,
        ← Function.iterate_succ_apply' F (k - 1), show (k - 1).succ = k by omega]
      exact ht
    have h2 : F^[t.val - 1] 0 = F^[k - 1] 0 := hFbij.1 h1
    have h3 : (⟨t.val - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := hπinj h2
    have h4 := congrArg Fin.val h3
    dsimp at h4
    omega

private lemma APCycle.orbit_antipal {k : ℕ} [NeZero k] (C : APCycle k) (t : ℕ) (ht : t ≤ k) :
    (fun y => -C.σ y)^[k - t] 0 = -((fun y => -C.σ y)^[t] 0) := by
  let F := fun y : Fin k => -C.σ y
  have hFbij := neg_comp_inv_bijective C.σ C.inv
  induction t with
  | zero =>
    simp only [Nat.sub_zero, Function.iterate_zero_apply, neg_zero]
    exact C.orbit_period
  | succ t ih =>
    have hprev := ih (by omega)
    have hstep : F (F^[k - (t + 1)] 0) = F (-(F^[t + 1] 0)) := by
      rw [← Function.iterate_succ_apply' F (k - (t + 1)),
        show (k - (t + 1)).succ = k - t by omega, hprev]
      simp only [F, Function.iterate_succ_apply', neg_neg, C.inv]
    exact hFbij.1 hstep

/-- Decomposition of a set of steps `A ⊆ Fin k` into `A.card` anti-palindromic Hamiltonian cycles. -/
private def StepDecomp (k : ℕ) [NeZero k] (A : Finset (Fin k)) : Prop :=
  ∃ f : Fin A.card → APCycle k, ∀ x : Fin k, Finset.univ.image (fun j => step (f j).σ x) = A

private lemma StepDecomp.union {k : ℕ} [NeZero k] {A B : Finset (Fin k)}
    (hdisj : Disjoint A B) (hA : StepDecomp k A) (hB : StepDecomp k B) :
    StepDecomp k (A ∪ B) := by
  obtain ⟨fA, hfA⟩ := hA
  obtain ⟨fB, hfB⟩ := hB
  have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  refine ⟨fun j => (finSumFinEquiv.symm (Fin.cast hcard j)).elim fA fB, ?_⟩
  intro x
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨j, rfl⟩
    cases h : finSumFinEquiv.symm (Fin.cast hcard j) with
    | inl i =>
      left
      have hm : step (fA i).σ x ∈ Finset.univ.image (fun i' => step (fA i').σ x) :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      simpa [hfA x] using hm
    | inr i =>
      right
      have hm : step (fB i).σ x ∈ Finset.univ.image (fun i' => step (fB i').σ x) :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      simpa [hfB x] using hm
  · rintro (hs | hs)
    · rw [← hfA x] at hs
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
      refine ⟨Fin.cast hcard.symm (finSumFinEquiv (Sum.inl i)), ?_⟩
      simpa using hi
    · rw [← hfB x] at hs
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
      refine ⟨Fin.cast hcard.symm (finSumFinEquiv (Sum.inr i)), ?_⟩
      simpa using hi

private lemma StepDecomp.empty (k : ℕ) [NeZero k] : StepDecomp k ∅ := by
  refine ⟨fun j => Fin.elim0 j, ?_⟩
  intro x
  ext a
  simp

private lemma StepDecomp.singleton {k : ℕ} [NeZero k] (s : Fin k) (hcop : Nat.Coprime s.val k) :
    StepDecomp k {s} := by
  let σ : Fin k → Fin k := fun x => -x - s
  have hinv : ∀ x, σ (σ x) = x := by intro x; dsimp [σ]; ring
  have hF : (fun y => -σ y) = (fun y => y + s) := by funext y; dsimp [σ]; ring
  have hham : ∀ x, ∃ t : Fin k, (fun y => -σ y)^[t.val] 0 = x := by
    rw [hF]
    apply ham_of_transitive (fun y => y + s) (add_left_injective s) 0
    intro x
    have hiter : ∀ t : ℕ, (fun y : Fin k => y + s)^[t] 0 = (t : Fin k) * s := by
      intro t; induction t with
      | zero => simp
      | succ t ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring
    by_cases hk1 : k = 1
    · refine ⟨0, ?_⟩
      subst hk1
      have : x = 0 := Subsingleton.elim x 0
      simpa [this]
    · have hkgt : 1 < k := by have := NeZero.pos k; omega
      obtain ⟨u, hu⟩ := exists_mod_inv hcop hkgt
      refine ⟨x.val * u, ?_⟩
      rw [hiter]
      apply Fin.ext
      rw [Fin.val_mul, Fin.val_natCast, Nat.mod_mul_mod, mul_assoc,
        Nat.mul_mod, show (u * s.val) % k = 1 by rw [mul_comm]; exact hu,
        mul_one, Nat.mod_mod_of_dvd _ dvd_rfl, Nat.mod_eq_of_lt x.isLt]
  refine ⟨fun _ => ⟨σ, hinv, hham⟩, ?_⟩
  intro x
  have hst : step σ x = s := by dsimp [step, σ]; ring
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨_, rfl⟩; exact hst
  · rintro rfl; exact ⟨⟨0, by simp⟩, hst⟩

private lemma StepDecomp.neg {k : ℕ} [NeZero k] {A : Finset (Fin k)} (hA : StepDecomp k A) :
    StepDecomp k (A.image (-·)) := by
  obtain ⟨f, hf⟩ := hA
  have hcard : (A.image (-·)).card = A.card := Finset.card_image_of_injective A neg_injective
  refine ⟨fun j =>
    let C := f (Fin.cast hcard j)
    let σ' : Fin k → Fin k := fun x => -C.σ (-x)
    ⟨σ', fun x => by dsimp [σ']; simp [C.inv], by
      apply ham_of_transitive (fun y => -σ' y) (neg_comp_inv_bijective σ' (fun x => by dsimp [σ']; simp [C.inv])).1 0
      intro x
      have hF' : ∀ y : Fin k, -σ' y = C.σ (-y) := by intro y; dsimp [σ']; simp
      -- Notice `F' y = C.σ (-y)` is literally the inverse of `F y = -C.σ y`!
      -- So `F'^[t] 0 = F^[k - t] 0` for `t ≤ k`!
      have hinvF : ∀ y : Fin k, (-σ' (-C.σ y)) = y := by intro y; dsimp [σ']; simp [C.inv]
      obtain ⟨t, ht⟩ := C.ham x
      refine ⟨k - t.val, ?_⟩
      have hiter : ∀ n : ℕ, n ≤ k → (fun y => -σ' y)^[n] 0 = (fun y => -C.σ y)^[k - n] 0 := by
        intro n hn
        induction n with
        | zero => simp [C.orbit_period]
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih (by omega)]
          have hsub : k - n = (k - (n + 1)) + 1 := by omega
          rw [hsub, Function.iterate_succ_apply', hinvF]
      rw [hiter (k - t.val) (Nat.sub_le k t.val), show k - (k - t.val) = t.val by omega, ht]⟩, ?_⟩
  intro x
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨step (f (Fin.cast hcard j)).σ (-x), ?_, ?_⟩
    · have hm : step (f (Fin.cast hcard j)).σ (-x) ∈ Finset.univ.image (fun i => step (f i).σ (-x)) :=
        Finset.mem_image.mpr ⟨Fin.cast hcard j, Finset.mem_univ _, rfl⟩
      rwa [hf (-x)] at hm
    · dsimp [step]; ring
  · rintro ⟨b, hb, rfl⟩
    rw [← hf (-x)] at hb
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hb
    refine ⟨Fin.cast hcard.symm i, ?_⟩
    have : step (f i).σ (-x) = b := hi
    dsimp [step] at this ⊢
    calc -(x + -(f (Fin.cast hcard (Fin.cast hcard.symm i))).σ (-x))
        = -(-(-x + (f i).σ (-x))) := by simp; ring
      _ = -b := by rw [this]

/-! ### Projection and `q`-step return map lemmas for `k = p * q` -/

private def proj {p q : ℕ} [NeZero (p * q)] [NeZero q] (x : Fin (p * q)) : Fin q :=
  ⟨x.val % q, Nat.mod_lt _ (NeZero.pos q)⟩

private lemma proj_zero {p q : ℕ} [NeZero (p * q)] [NeZero q] : proj (p := p) (q := q) 0 = 0 := by
  apply Fin.ext; simp [proj]

private lemma proj_add_natCast {p q : ℕ} [NeZero (p * q)] [NeZero q]
    (x : Fin (p * q)) (n : ℕ) :
    proj (p := p) (q := q) (x + (n : Fin (p * q))) = proj x + (n : Fin q) := by
  apply Fin.ext
  have hdvd : q ∣ p * q := dvd_mul_left q p
  simp only [proj, Fin.val_add, Fin.val_natCast]
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod]

private lemma proj_neg {p q : ℕ} [NeZero (p * q)] [NeZero q] (x : Fin (p * q)) :
    proj (p := p) (q := q) (-x) = -proj x := by
  have h : proj (p := p) (q := q) (x + (-x)) = proj x + proj (-x) := by
    have h1 := proj_add_natCast (p := p) (q := q) x (-x).val
    have hx1 : ((-x).val : Fin (p * q)) = -x := by apply Fin.ext; simp [Nat.mod_eq_of_lt (-x).isLt]
    have hx2 : ((-x).val : Fin q) = proj (-x) := by apply Fin.ext; simp [proj]
    rwa [hx1, hx2] at h1
  rw [add_neg_cancel, proj_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma proj_add {p q : ℕ} [NeZero (p * q)] [NeZero q] (x y : Fin (p * q)) :
    proj (p := p) (q := q) (x + y) = proj x + proj y := by
  have h1 := proj_add_natCast (p := p) (q := q) x y.val
  have hy : (y.val : Fin (p * q)) = y := by apply Fin.ext; simp [Nat.mod_eq_of_lt y.isLt]
  have hy' : (y.val : Fin q) = proj y := by apply Fin.ext; simp [proj]
  rw [hy, hy'] at h1
  exact h1

private lemma proj_sub {p q : ℕ} [NeZero (p * q)] [NeZero q] (x y : Fin (p * q)) :
    proj (p := p) (q := q) (x - y) = proj x - proj y := by
  rw [sub_eq_add_neg, proj_add, proj_neg, ← sub_eq_add_neg]

private lemma proj_mul_q {p q : ℕ} [NeZero (p * q)] [NeZero q] (m : ℕ) :
    proj (p := p) (q := q) ((m * q : ℕ) : Fin (p * q)) = 0 := by
  apply Fin.ext
  simp only [proj, Fin.val_natCast, Fin.val_zero]
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left q p), Nat.mul_mod_left]

private lemma coprime_sub_self_q {r q : ℕ} (hr : r ≤ q) (hcop : Nat.Coprime r q) :
    Nat.Coprime (q - r) q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  rw [← hcop.gcd_eq_one]
  apply Nat.dvd_gcd
  · have h1 : Nat.gcd (q - r) q ∣ q - r := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (q - r) q ∣ q := Nat.gcd_dvd_right _ _
    have h2' : Nat.gcd (q - r) q ∣ (q - r) + r := by rwa [Nat.sub_add_cancel hr]
    exact (Nat.dvd_add_right h1).mp h2'
  · exact Nat.gcd_dvd_right _ _

private lemma proj_eq_iff_exists_mul {p q : ℕ} [NeZero (p * q)] [NeZero q]
    (x y : Fin (p * q)) :
    proj (p := p) (q := q) x = proj y ↔ ∃ d : ℕ, d < p ∧ y = x + ((d * q : ℕ) : Fin (p * q)) := by
  have hq : 0 < q := NeZero.pos q
  have hp : 0 < p := by
    by_contra h; push_neg at h
    have hp0 : p = 0 := by omega
    have := NeZero.ne (p * q); simp [hp0] at this
  constructor
  · intro h
    have hdiff : proj (p := p) (q := q) (y - x) = 0 := by rw [proj_sub, h, sub_self]
    have hmod : (y - x).val % q = 0 := congrArg Fin.val hdiff
    have hdvd : q ∣ (y - x).val := Nat.dvd_of_mod_eq_zero hmod
    let d := (y - x).val / q
    have hd : d < p := by
      have hlt : (y - x).val < q * p := by
        have h1 : (y - x).val < p * q := (y - x).isLt
        nlinarith
      exact Nat.div_lt_of_lt_mul hlt
    refine ⟨d, hd, ?_⟩
    have hmul : d * q = (y - x).val := Nat.div_mul_cancel hdvd
    have hcast : ((d * q : ℕ) : Fin (p * q)) = y - x := by
      apply Fin.ext; rw [Fin.val_natCast, hmul, Nat.mod_eq_of_lt (y - x).isLt]
    rw [hcast]; ring
  · rintro ⟨d, _, rfl⟩
    rw [proj_add_natCast]
    have : ((d * q : ℕ) : Fin q) = 0 := by apply Fin.ext; simp
    rw [this, add_zero]

/-- If `F` projects to a `q`-cycle `F̄` on `Fin q` and `F^[q] x = x + c * q` with `p ∤ c`,
    then `F` is transitive on `Fin (p * q)`. -/
private lemma ham_of_proj_shift {p q : ℕ} [NeZero (p * q)] [NeZero q]
    (hp : Nat.Prime p) (F : Fin (p * q) → Fin (p * q)) (hinj : Function.Injective F)
    (Fbar : Fin q → Fin q) (hproj : ∀ x, proj (F x) = Fbar (proj x))
    (hbar_trans : ∀ y : Fin q, ∃ r : ℕ, Fbar^[r] 0 = y)
    (c : ℕ) (hc : ¬(p ∣ c))
    (hret : ∀ x : Fin (p * q), F^[q] x = x + ((c * q : ℕ) : Fin (p * q))) :
    ∀ x, ∃ t : Fin (p * q), F^[t.val] 0 = x := by
  apply ham_of_transitive F hinj 0
  have hproj_iter : ∀ n x, proj (F^[n] x) = Fbar^[n] (proj x) := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hproj, ih]
  have hmul_iter : ∀ m x, F^[m * q] x = x + ((m * c * q : ℕ) : Fin (p * q)) := by
    intro m; induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, hret, ih]
      push_cast; ring
  have hcop : Nat.Coprime c p := (hp.coprime_iff_not_dvd.mpr hc).symm
  obtain ⟨u, hu⟩ := exists_mod_inv hcop hp.one_lt
  intro x
  obtain ⟨r, hr⟩ := hbar_trans (proj x)
  have hp_eq : proj (F^[r] 0) = proj x := by rw [hproj_iter, proj_zero, hr]
  obtain ⟨d, _, hd⟩ := (proj_eq_iff_exists_mul (F^[r] 0) x).mp hp_eq
  refine ⟨(d * u) * q + r, ?_⟩
  rw [Function.iterate_add_apply, hmul_iter, hd]
  congr 1
  apply Fin.ext
  have hmod : (d * u * c) % p = d % p := by
    rw [mul_assoc, Nat.mul_mod, show (u * c) % p = 1 by rw [mul_comm]; exact hu,
      mul_one, Nat.mod_mod_of_dvd _ dvd_rfl]
  simp only [Fin.val_natCast]
  rw [show d * u * c * q = (d * u * c) * q by ring,
    Nat.mul_mod_mul_right q (d * u * c) p, Nat.mul_mod_mul_right q d p, hmod]

/-- For `F x = x + stepNat (proj x)` lifting a `q`-cycle `Fbar`, `F^[q] x = x + ∑_{y : Fin q} stepNat y`. -/
private lemma iter_q_of_proj_step {p q : ℕ} [NeZero (p * q)] [NeZero q]
    (stepNat : Fin q → ℕ)
    (Fbar : Fin q → Fin q)
    (hstep_proj : ∀ y : Fin q, y + (stepNat y : Fin q) = Fbar y)
    (hbar_bij : ∀ y₀ : Fin q, Function.Bijective (fun t : Fin q => Fbar^[t.val] y₀))
    (x : Fin (p * q)) :
    (fun z : Fin (p * q) => z + (stepNat (proj z) : Fin (p * q)))^[q] x =
      x + (((∑ y : Fin q, stepNat y : ℕ) : Fin (p * q))) := by
  let F : Fin (p * q) → Fin (p * q) := fun z => z + (stepNat (proj z) : Fin (p * q))
  have hproj : ∀ z, proj (F z) = Fbar (proj z) := by
    intro z; dsimp [F]; rw [proj_add_natCast, hstep_proj]
  have hproj_iter : ∀ n z, proj (F^[n] z) = Fbar^[n] (proj z) := by
    intro n; induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hproj, ih]
  have hiter : ∀ n, F^[n] x = x + (((∑ t ∈ Finset.range n, stepNat (Fbar^[t] (proj x)) : ℕ) : Fin (p * q))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ]
      dsimp [F]
      rw [← ih, hproj_iter, ih]
      push_cast; ring
  rw [hiter q]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (fun t => stepNat (Fbar^[t] (proj x))) q]
  exact Fintype.sum_bijective (fun t : Fin q => Fbar^[t.val] (proj x)) (hbar_bij (proj x)) _ _ (fun _ => rfl)

private lemma APCycle.orbit_bijective_from {q : ℕ} [NeZero q] (C : APCycle q) (y₀ : Fin q) :
    Function.Bijective (fun t : Fin q => (fun y => -C.σ y)^[t.val] y₀) := by
  let F := fun y : Fin q => -C.σ y
  have hFbij := neg_comp_inv_bijective C.σ C.inv
  obtain ⟨t₀, ht₀⟩ := C.ham y₀
  have hsurj : Function.Surjective (fun t : Fin q => F^[t.val] y₀) := by
    intro z
    obtain ⟨t₁, ht₁⟩ := C.ham z
    have hq : 0 < q := NeZero.pos q
    let d := (t₁.val + q - t₀.val) % q
    refine ⟨⟨d, Nat.mod_lt _ hq⟩, ?_⟩
    dsimp
    change F^[d] y₀ = z
    rw [← ht₀, ← Function.iterate_add_apply]
    have hmod : (d + t₀.val) % q = t₁.val := by
      dsimp [d]
      rw [Nat.mod_add_mod, show t₁.val + q - t₀.val + t₀.val = t₁.val + q by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt t₁.isLt]
    have hper : ∀ n, F^[n] 0 = F^[n % q] 0 := by
      intro n
      have hmul : ∀ m, F^[m * q] 0 = 0 := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.succ_mul, Function.iterate_add_apply, show F^[q] 0 = 0 from C.orbit_period, ih]
      conv_lhs => rw [← Nat.div_add_mod n q, mul_comm, add_comm, Function.iterate_add_apply, hmul]
    rw [hper, hmod, ht₁]
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

/-! ### Part A: Lifting a `StepDecomp q A` to `L` shifts on `Fin (p * q)` -/

private lemma StepDecomp.lift {p q : ℕ} [NeZero (p * q)] [NeZero q]
    (hp : Nat.Prime p) (hq_odd : q % 2 = 1) (hq_ge : 3 ≤ q)
    {L : ℕ} (hL_lo : 2 ≤ L) (hL_hi : L < p)
    {A : Finset (Fin q)} (hA : StepDecomp q A) :
    StepDecomp (p * q) ((A ×ˢ Finset.range L).image (fun aj : Fin q × ℕ => ((aj.1.val + aj.2 * q : ℕ) : Fin (p * q)))) := by
  obtain ⟨f, hf⟩ := hA
  have hp_pos : 0 < p := hp.pos
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hq_pos : 0 < q := by omega
  let embed : Fin q × ℕ → Fin (p * q) := fun aj => ((aj.1.val + aj.2 * q : ℕ) : Fin (p * q))
  have hembed_inj : Set.InjOn embed (A ×ˢ Finset.range L : Finset (Fin q × ℕ)) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at ha hb
    have hlt1 : a.1.val + a.2 * q < p * q := by nlinarith [a.1.isLt]
    have hlt2 : b.1.val + b.2 * q < p * q := by nlinarith [b.1.isLt]
    have hval := congrArg Fin.val heq
    simp only [embed, Fin.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
    have hmod : a.1.val = b.1.val := by
      have := congrArg (· % q) hval
      simp [Nat.mod_eq_of_lt a.1.isLt, Nat.mod_eq_of_lt b.1.isLt] at this
      exact this
    have hdiv : a.2 = b.2 := by nlinarith
    exact Prod.ext (Fin.ext hmod) hdiv
  have hcard : ((A ×ˢ Finset.range L).image embed).card = A.card * L := by
    rw [Finset.card_image_of_injOn hembed_inj, Finset.card_product, Finset.card_range]
  -- Lift each single `C : APCycle q` to `L` cycles `Fin L → APCycle (p * q)`.
  have lift_one : ∀ C : APCycle q, ∃ g : Fin L → APCycle (p * q),
      ∀ x : Fin (p * q), Finset.univ.image (fun j => step (g j).σ x) =
        (Finset.range L).image (fun j => (((step C.σ (proj x)).val + j * q : ℕ) : Fin (p * q))) := by
    intro C
    let sbar : Fin q → ℕ := fun y => (step C.σ y).val
    let Fbar : Fin q → Fin q := fun y => -C.σ y
    have hstep_proj : ∀ y : Fin q, y + (sbar y : Fin q) = Fbar y := by
      intro y
      have h1 : (sbar y : Fin q) = step C.σ y := by apply Fin.ext; simp [sbar, Nat.mod_eq_of_lt]
      rw [h1]; dsimp [step, Fbar]; ring
    -- `∑ y, sbar y` is divisible by `q` because `Fbar^[q] 0 = 0`.
    let Δ0 : ℕ := ∑ y : Fin q, sbar y
    have hΔ0_dvd : q ∣ Δ0 := by
      have hsum_fin : (Δ0 : Fin q) = 0 := by
        have hiter : ∀ n : ℕ, Fbar^[n] 0 = (((∑ t ∈ Finset.range n, sbar (Fbar^[t] 0) : ℕ) : Fin q)) := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            rw [Function.iterate_succ_apply', Finset.sum_range_succ, Nat.cast_add, ← ih, hstep_proj]
        have hq0 := C.orbit_period
        change Fbar^[q] 0 = 0 at hq0
        rw [hiter q, ← Fin.sum_univ_eq_sum_range (fun t => sbar (Fbar^[t] 0)) q,
          Fintype.sum_bijective (fun t : Fin q => Fbar^[t.val] 0) C.orbit_bijective _ _ (fun _ => rfl)] at hq0
        exact hq0
      have hval := congrArg Fin.val hsum_fin
      simp only [Fin.val_natCast, Fin.val_zero] at hval
      exact Nat.dvd_of_mod_eq_zero hval
    let c0 : ℕ := Δ0 / q
    have hΔ0_eq : Δ0 = c0 * q := (Nat.div_mul_cancel hΔ0_dvd).symm
    -- Find the unique fixed point `x0` of `C.σ` (`q` is odd -> `x0 = Fbar^[(q-1)/2] 0`).
    let x0 : Fin q := Fbar^[(q - 1) / 2] 0
    have hx0_fix : C.σ x0 = x0 := by
      have hanti := C.orbit_antipal ((q - 1) / 2) (by omega)
      have hsub : q - (q - 1) / 2 = (q - 1) / 2 + 1 := by omega
      rw [hsub, Function.iterate_succ_apply'] at hanti
      -- `Fbar x0 = -x0`, i.e. `-C.σ x0 = -x0`, so `C.σ x0 = x0`!
      exact neg_inj.mp hanti
    -- Find a non-fixed pair `{x1, C.σ x1}` (since `q ≥ 3`, take `x1 = 0` if `C.σ 0 ≠ 0`, else `Fbar 0`).
    have hex_pair : ∃ x1 : Fin q, C.σ x1 ≠ x1 := by
      by_cases h0 : C.σ 0 = 0
      · -- Wait: `C.σ 0 = 0` means `Fbar 0 = 0`, contradicting `C.orbit_bijective` since `q ≥ 3`!
        exfalso
        have hF0 : Fbar 0 = 0 := by dsimp [Fbar]; rw [h0, neg_zero]
        have h1 : Fbar^[1] 0 = Fbar^[0] 0 := by simp [hF0]
        have := C.orbit_bijective.1 (a₁ := ⟨1, by omega⟩) (a₂ := ⟨0, by omega⟩) h1
        have := congrArg Fin.val this; simp at this
      · exact ⟨0, h0⟩
    obtain ⟨x1, hx1⟩ := hex_pair
    -- Choose `useSet : Finset (Fin q)` (invariant under `C.σ`, size `w ∈ {1, 2}`) and `perm : Equiv.Perm (Fin L)`
    -- so that for every `j : Fin L`, `¬(p ∣ (c0 + (q - w) * j + w * perm j))` (mod `p`).
    have hchoose : ∃ (useSet : Finset (Fin q)) (perm : Equiv.Perm (Fin L)),
        (∀ y, y ∈ useSet ↔ C.σ y ∈ useSet) ∧
        ∀ j : Fin L, ¬(p ∣ (c0 + (q - useSet.card) * j.val + useSet.card * (perm j).val)) := by
      have hU1_inv : ∀ y, y ∈ ({x0} : Finset (Fin q)) ↔ C.σ y ∈ ({x0} : Finset (Fin q)) := by
        intro y
        simp only [Finset.mem_singleton]
        constructor
        · rintro rfl; exact hx0_fix
        · intro h; rw [← C.inv y, h, hx0_fix]
      have hU2_inv : ∀ y, y ∈ ({x1, C.σ x1} : Finset (Fin q)) ↔ C.σ y ∈ ({x1, C.σ x1} : Finset (Fin q)) := by
        intro y
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl); exact Or.inr rfl; exact Or.inl (C.inv x1)
        · rintro (h | h)
          · right; rw [← C.inv y, h]
          · left; rw [← C.inv y, h, C.inv]
      have hU1_card : ({x0} : Finset (Fin q)).card = 1 := Finset.card_singleton x0
      have hU2_card : ({x1, C.σ x1} : Finset (Fin q)).card = 2 := Finset.card_pair hx1.symm
      by_cases hpq : p ∣ q
      · by_cases hpc : p ∣ c0
        · -- `p ∣ q` and `p ∣ c0`: use `U1 = {x0}` and cyclic shift `j ↦ (j + 1) mod L`.
          let rot : Equiv.Perm (Fin L) :=
            { toFun := fun j => ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩
              invFun := fun j => ⟨(j.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
              left_inv := fun j => by
                apply Fin.ext; dsimp
                by_cases hj : j.val + 1 < L
                · rw [Nat.mod_eq_of_lt hj, show j.val + 1 + L - 1 = j.val + L by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
                · have hjeq : j.val = L - 1 := by omega
                  rw [hjeq, show L - 1 + 1 = L by omega, Nat.mod_self, zero_add,
                    Nat.mod_eq_of_lt (by omega)]
              right_inv := fun j => by
                apply Fin.ext; dsimp
                by_cases hj : j.val = 0
                · rw [hj, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
                    show L - 1 + 1 = L by omega, Nat.mod_self]
                · rw [show j.val + L - 1 = (j.val - 1) + L by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : j.val - 1 < L),
                    show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt] }
          refine ⟨{x0}, rot, hU1_inv, ?_⟩
          intro j hdvd
          rw [hU1_card, one_mul] at hdvd
          -- `(c0 + (q - 1) * j + rot j) + j = c0 + q * j + rot j`
          have h1 : p ∣ (c0 + (q - 1) * j.val + (rot j).val) := hdvd
          have h2 : p ∣ (c0 + q * j.val) := dvd_add hpc (dvd_mul_of_dvd_left hpq j.val)
          by_cases hj : j.val + 1 < L
          · have hrot : (rot j).val = j.val + 1 := Nat.mod_eq_of_lt hj
            have hsum : c0 + (q - 1) * j.val + (rot j).val = (c0 + q * j.val) + 1 := by
              rw [hrot]; zify [show 1 ≤ q by omega]; ring
            rw [hsum] at h1
            have h1' : p ∣ 1 := (Nat.dvd_add_right h2).mp h1
            exact hp.not_dvd_one h1'
          · have hjeq : j.val = L - 1 := by omega
            have hrot : (rot j).val = 0 := by
              dsimp [rot]; rw [hjeq, show L - 1 + 1 = L by omega, Nat.mod_self]
            have hsum : c0 + (q - 1) * j.val + (rot j).val + (L - 1) = c0 + q * j.val := by
              rw [hrot, hjeq]; zify [show 1 ≤ q by omega, show 1 ≤ L by omega]; ring
            have h3 : p ∣ (L - 1) := by
              have : (L - 1) + (c0 + (q - 1) * j.val + (rot j).val) = c0 + q * j.val := by omega
              exact (Nat.dvd_add_left h1).mp (this ▸ h2)
            have hle := Nat.le_of_dvd (by omega) h3
            omega
        · -- `p ∣ q` and `¬(p ∣ c0)`: use `U1 = {x0}` and `perm = 1`.
          refine ⟨{x0}, 1, hU1_inv, ?_⟩
          intro j hdvd
          rw [hU1_card] at hdvd
          have hsum : c0 + (q - 1) * j.val + j.val = c0 + q * j.val := by
            zify [show 1 ≤ q by omega]; ring
          rw [Equiv.Perm.one_apply, one_mul, hsum] at hdvd
          exact hpc ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpq j.val)).mp hdvd)
      · -- `¬(p ∣ q)`: at most one `j : Fin L` has `p ∣ (c0 + q * j)`.
        by_cases hbad : ∃ j : Fin L, p ∣ (c0 + q * j.val)
        · obtain ⟨j₀, hj₀⟩ := hbad
          -- Pick `j₁ ≠ j₀` in `Fin L` (since `L ≥ 2`).
          let j₁ : Fin L := if j₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hjne : j₀ ≠ j₁ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp [j₁] at hv
            by_cases h0 : j₀.val = 0
            · rw [if_pos h0] at hv; simp at hv; omega
            · rw [if_neg h0] at hv; simp at hv; exact h0 hv
          have hjne_p : ¬(p ∣ (if j₀.val < j₁.val then j₁.val - j₀.val else j₀.val - j₁.val)) := by
            intro hd
            have hpos : 0 < (if j₀.val < j₁.val then j₁.val - j₀.val else j₀.val - j₁.val) := by
              have : j₀.val ≠ j₁.val := Fin.val_ne_of_ne hjne
              split_ifs <;> omega
            have hle := Nat.le_of_dvd hpos hd
            split_ifs at hle <;> omega
          let sw : Equiv.Perm (Fin L) := Equiv.swap j₀ j₁
          -- Helper: for `j ∉ {j₀, j₁}`, `¬(p ∣ c0 + q * j)`.
          have hgood_other : ∀ j : Fin L, j ≠ j₀ → ¬(p ∣ (c0 + q * j.val)) := by
            intro j hj hdvd
            -- `(c0 + q * j) - (c0 + q * j₀) = q * (j - j₀)` is divisible by `p`.
            have hd_diff : p ∣ q * (if j₀.val < j.val then j.val - j₀.val else j₀.val - j.val) := by
              split_ifs with hlt
              · have : (c0 + q * j₀.val) + q * (j.val - j₀.val) = c0 + q * j.val := by
                  zify [le_of_lt hlt]; ring
                exact (Nat.dvd_add_right hj₀).mp (this ▸ hdvd)
              · have hle : j.val ≤ j₀.val := by omega
                have : (c0 + q * j.val) + q * (j₀.val - j.val) = c0 + q * j₀.val := by
                  zify [hle]; ring
                exact (Nat.dvd_add_right hdvd).mp (this ▸ hj₀)
            rcases hp.dvd_mul.mp hd_diff with h1 | h2
            · exact hpq h1
            · have hpos : 0 < (if j₀.val < j.val then j.val - j₀.val else j₀.val - j.val) := by
                have := Fin.val_ne_of_ne hj; split_ifs <;> omega
              have hle := Nat.le_of_dvd hpos h2
              split_ifs at hle <;> omega
          by_cases hqm1 : p ∣ (q - 1)
          · -- `p ∣ (q - 1)`: use `U2 = {x1, C.σ x1}` (card 2) and `sw = swap j₀ j₁`.
            refine ⟨{x1, C.σ x1}, sw, hU2_inv, ?_⟩
            intro j hdvd
            rw [hU2_card] at hdvd
            by_cases hje0 : j = j₀
            · rw [hje0] at hdvd
              have hsw : sw j₀ = j₁ := Equiv.swap_apply_left j₀ j₁
              rw [hsw] at hdvd
              -- `c0 + (q - 2) * j₀ + 2 * j₁ = (c0 + q * j₀) + 2 * (j₁ - j₀)`
              have h2d : p ∣ 2 * (if j₀.val < j₁.val then j₁.val - j₀.val else j₀.val - j₁.val) := by
                split_ifs with hlt
                · have : (c0 + q * j₀.val) + 2 * (j₁.val - j₀.val) = c0 + (q - 2) * j₀.val + 2 * j₁.val := by
                    zify [show 2 ≤ q by omega, le_of_lt hlt]; ring
                  exact (Nat.dvd_add_right hj₀).mp (this ▸ hdvd)
                · have hle : j₁.val ≤ j₀.val := by omega
                  have : (c0 + (q - 2) * j₀.val + 2 * j₁.val) + 2 * (j₀.val - j₁.val) = c0 + q * j₀.val := by
                    zify [show 2 ≤ q by omega, hle]; ring
                  exact (Nat.dvd_add_right hdvd).mp (this ▸ hj₀)
              rcases hp.dvd_mul.mp h2d with hp2 | hpd
              · have := Nat.le_of_dvd (by omega) hp2; omega
              · exact hjne_p hpd
            · by_cases hje1 : j = j₁
              · subst hje1
                have hsw : sw j₁ = j₀ := Equiv.swap_apply_right j₀ j₁
                rw [hsw] at hdvd
                -- `c0 + (q - 2) * j₁ + 2 * j₀ = (c0 + q * j₀) + (q - 2) * (j₁ - j₀)`
                -- and `q - 2 = (q - 1) - 1 ≡ -1 (mod p)`!
                have hdvdZ : (p : ℤ) ∣ ((c0 : ℤ) + ((q : ℤ) - 2) * j₁.val + 2 * j₀.val) := by
                  have hcast : ((c0 + (q - 2) * j₁.val + 2 * j₀.val : ℕ) : ℤ) =
                      (c0 : ℤ) + ((q : ℤ) - 2) * j₁.val + 2 * j₀.val := by
                    zify [show 2 ≤ q by omega]
                  rw [← hcast]; exact_mod_cast hdvd
                have hj0Z : (p : ℤ) ∣ ((c0 : ℤ) + (q : ℤ) * j₀.val) := by exact_mod_cast hj₀
                have hqm1Z : (p : ℤ) ∣ ((q : ℤ) - 1) := by
                  have : (((q - 1 : ℕ) : ℤ)) = (q : ℤ) - 1 := by zify [show 1 ≤ q by omega]
                  rw [← this]; exact_mod_cast hqm1
                have hdiffZ : (p : ℤ) ∣ ((j₀.val : ℤ) - j₁.val) := by
                  have hid : ((j₀.val : ℤ) - j₁.val) =
                      ((c0 : ℤ) + ((q : ℤ) - 2) * j₁.val + 2 * j₀.val) -
                      ((c0 : ℤ) + (q : ℤ) * j₀.val) - ((q : ℤ) - 1) * ((j₁.val : ℤ) - j₀.val) := by ring
                  rw [hid]
                  exact dvd_sub (dvd_sub hdvdZ hj0Z) (dvd_mul_of_dvd_left hqm1Z _)
                have hnat : p ∣ (if j₀.val < j₁.val then j₁.val - j₀.val else j₀.val - j₁.val) := by
                  split_ifs with hlt
                  · have hneg : (p : ℤ) ∣ ((j₁.val - j₀.val : ℕ) : ℤ) := by
                      have : ((j₁.val - j₀.val : ℕ) : ℤ) = -((j₀.val : ℤ) - j₁.val) := by
                        zify [le_of_lt hlt]; ring
                      rw [this]; exact dvd_neg.mpr hdiffZ
                    exact Int.ofNat_dvd.mp hneg
                  · have hle : j₁.val ≤ j₀.val := by omega
                    have hpos : (p : ℤ) ∣ ((j₀.val - j₁.val : ℕ) : ℤ) := by
                      have : ((j₀.val - j₁.val : ℕ) : ℤ) = (j₀.val : ℤ) - j₁.val := by zify [hle]
                      rw [this]; exact hdiffZ
                    exact Int.ofNat_dvd.mp hpos
                exact hjne_p hnat
              · have hsw : sw j = j := Equiv.swap_apply_of_ne_of_ne hje0 hje1
                rw [hsw] at hdvd
                have hsum : c0 + (q - 2) * j.val + 2 * j.val = c0 + q * j.val := by
                  zify [show 2 ≤ q by omega]; ring
                rw [hsum] at hdvd
                exact hgood_other j hje0 hdvd
          · -- `¬(p ∣ (q - 1))`: use `U1 = {x0}` (card 1) and `sw = swap j₀ j₁`!
            refine ⟨{x0}, sw, hU1_inv, ?_⟩
            intro j hdvd
            rw [hU1_card, one_mul] at hdvd
            by_cases hje0 : j = j₀
            · subst hje0
              rw [Equiv.swap_apply_left] at hdvd
              have h1d : p ∣ (if j.val < j₁.val then j₁.val - j.val else j.val - j₁.val) := by
                split_ifs with hlt
                · have hle : j.val ≤ j₁.val := le_of_lt hlt
                  have : (c0 + q * j.val) + (j₁.val - j.val) = c0 + (q - 1) * j.val + j₁.val := by
                    zify [show 1 ≤ q by omega, hle]; ring
                  exact (Nat.dvd_add_right hj₀).mp (this ▸ hdvd)
                · have hle : j₁.val ≤ j.val := by omega
                  have : (c0 + (q - 1) * j.val + j₁.val) + (j.val - j₁.val) = c0 + q * j.val := by
                    zify [show 1 ≤ q by omega, hle]; ring
                  exact (Nat.dvd_add_right hdvd).mp (this ▸ hj₀)
              exact hjne_p h1d
            · by_cases hje1 : j = j₁
              · subst hje1
                rw [Equiv.swap_apply_right] at hdvd
                have hd_mul : p ∣ (q - 1) * (if j₀.val < j₁.val then j₁.val - j₀.val else j₀.val - j₁.val) := by
                  split_ifs with hlt
                  · have : (c0 + q * j₀.val) + (q - 1) * (j₁.val - j₀.val) = c0 + (q - 1) * j₁.val + j₀.val := by
                      zify [show 1 ≤ q by omega, le_of_lt hlt]; ring
                    exact (Nat.dvd_add_right hj₀).mp (this ▸ hdvd)
                  · have hle : j₁.val ≤ j₀.val := by omega
                    have : (c0 + (q - 1) * j₁.val + j₀.val) + (q - 1) * (j₀.val - j₁.val) = c0 + q * j₀.val := by
                      zify [show 1 ≤ q by omega, hle]; ring
                    exact (Nat.dvd_add_right hdvd).mp (this ▸ hj₀)
                rcases hp.dvd_mul.mp hd_mul with h1 | h2
                · exact hqm1 h1
                · exact hjne_p h2
              · rw [Equiv.swap_apply_of_ne_of_ne hje0 hje1] at hdvd
                have hsum : c0 + (q - 1) * j.val + j.val = c0 + q * j.val := by
                  zify [show 1 ≤ q by omega]; ring
                rw [hsum] at hdvd
                exact hgood_other j hje0 hdvd
        · -- No `j : Fin L` has `p ∣ c0 + q * j`: use `U1 = {x0}` and `perm = 1`.
          push_neg at hbad
          refine ⟨{x0}, 1, hU1_inv, ?_⟩
          intro j hdvd
          rw [hU1_card, Equiv.Perm.one_apply, one_mul] at hdvd
          have hsum : c0 + (q - 1) * j.val + j.val = c0 + q * j.val := by
            zify [show 1 ≤ q by omega]; ring
          rw [hsum] at hdvd
          exact hbad j hdvd
    obtain ⟨useSet, perm, hU_inv, hU_ndvd⟩ := hchoose
    -- Define the `L` lifted involutions!
    let stepJ (j : Fin L) (y : Fin q) : ℕ := sbar y + (if y ∈ useSet then (perm j).val else j.val) * q
    let σJ (j : Fin L) (x : Fin (p * q)) : Fin (p * q) := -x - (stepJ j (proj x) : Fin (p * q))
    have hσJ_proj : ∀ j x, proj (σJ j x) = C.σ (proj x) := by
      intro j x
      dsimp [σJ, stepJ]
      rw [proj_sub, proj_neg]
      have hcast : proj (p := p) (q := q) (((sbar (proj x) + (if proj x ∈ useSet then (perm j).val else j.val) * q : ℕ) : Fin (p * q))) =
          step C.σ (proj x) := by
        apply Fin.ext
        simp only [proj, Fin.val_natCast]
        have hdvd : q ∣ p * q := dvd_mul_left q p
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (step C.σ (proj x)).isLt
      rw [hcast]; dsimp [step]; ring
    have hσJ_inv : ∀ j x, σJ j (σJ j x) = x := by
      intro j x
      have hp1 : proj (σJ j x) = C.σ (proj x) := hσJ_proj j x
      have hs_eq : sbar (C.σ (proj x)) = sbar (proj x) := by
        dsimp [sbar, step]; rw [C.inv, add_comm]
      have hu_eq : (C.σ (proj x) ∈ useSet) ↔ (proj x ∈ useSet) := (hU_inv (proj x)).symm
      have hstep_eq : stepJ j (proj (σJ j x)) = stepJ j (proj x) := by
        rw [hp1]; dsimp [stepJ]; rw [hs_eq]; simp [hu_eq]
      dsimp [σJ]
      rw [hstep_eq]
      ring
    have hσJ_ham : ∀ j x, ∃ t : Fin (p * q), (fun y => -σJ j y)^[t.val] 0 = x := by
      intro j
      have hF_eq : (fun y => -σJ j y) = (fun y => y + (stepJ j (proj y) : Fin (p * q))) := by
        funext y; dsimp [σJ]; ring
      rw [hF_eq]
      have hstep_proj' : ∀ y : Fin q, y + (stepJ j y : Fin q) = Fbar y := by
        intro y
        have : (stepJ j y : Fin q) = (sbar y : Fin q) := by
          apply Fin.ext; dsimp [stepJ]
          split_ifs <;> simp [Fin.val_natCast, Nat.add_mul_mod_self_right]
        rw [this]; exact hstep_proj y
      have hsum_stepJ : ∑ y : Fin q, stepJ j y =
          (c0 + (q - useSet.card) * j.val + useSet.card * (perm j).val) * q := by
        dsimp [stepJ]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, show ∑ x : Fin q, sbar x = Δ0 from rfl, hΔ0_eq]
        have hsum_ite : ∑ y : Fin q, (if y ∈ useSet then (perm j).val else j.val) =
            useSet.card * (perm j).val + (q - useSet.card) * j.val := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
          have h1 : (Finset.univ.filter (· ∈ useSet)).card = useSet.card := by
            congr 1; ext y; simp
          have h2 : (Finset.univ.filter (· ∉ useSet)).card = q - useSet.card := by
            have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q))) (p := (· ∈ useSet))
            rw [h1, Finset.card_univ, Fintype.card_fin] at this
            omega
          rw [h1, h2]
        rw [hsum_ite]; ring
      apply ham_of_proj_shift hp _
        (by rw [← hF_eq]; exact (neg_comp_inv_bijective (σJ j) (hσJ_inv j)).1)
        Fbar (fun y => by rw [proj_add_natCast, hstep_proj'])
        (fun y => by obtain ⟨t, ht⟩ := C.ham y; exact ⟨t.val, ht⟩)
        (c0 + (q - useSet.card) * j.val + useSet.card * (perm j).val)
        (hU_ndvd j)
      intro x
      rw [iter_q_of_proj_step (stepJ j) Fbar hstep_proj' (C.orbit_bijective_from) x, hsum_stepJ]
    refine ⟨fun j => ⟨σJ j, hσJ_inv j, hσJ_ham j⟩, ?_⟩
    intro x
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    have hstep_val : ∀ j : Fin L, step (σJ j) x = (stepJ j (proj x) : Fin (p * q)) := by
      intro j; dsimp [step, σJ]; ring
    by_cases hxU : proj x ∈ useSet
    · constructor
      · rintro ⟨j, rfl⟩
        refine ⟨(perm j).val, (perm j).isLt, ?_⟩
        rw [hstep_val]; dsimp [stepJ, sbar]; simp [hxU]
      · rintro ⟨r, hr, rfl⟩
        refine ⟨perm.symm ⟨r, hr⟩, ?_⟩
        rw [hstep_val]; dsimp [stepJ, sbar]; simp [hxU]
    · constructor
      · rintro ⟨j, rfl⟩
        refine ⟨j.val, j.isLt, ?_⟩
        rw [hstep_val]; dsimp [stepJ, sbar]; simp [hxU]
      · rintro ⟨r, hr, rfl⟩
        refine ⟨⟨r, hr⟩, ?_⟩
        rw [hstep_val]; dsimp [stepJ, sbar]; simp [hxU]
  -- Assemble all `A.card * L` lifted cycles!
  choose g hg using fun i : Fin A.card => lift_one (f i)
  refine ⟨fun idx =>
    let pair := finProdFinEquiv.symm (Fin.cast hcard idx)
    g pair.1 pair.2, ?_⟩
  intro x
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨idx, rfl⟩
    let pair := finProdFinEquiv.symm (Fin.cast hcard idx)
    have hmem : step (g pair.1 pair.2).σ x ∈
        (Finset.range L).image (fun j => (((step (f pair.1).σ (proj x)).val + j * q : ℕ) : Fin (p * q))) := by
      rw [← hg pair.1 x]
      exact Finset.mem_image.mpr ⟨pair.2, Finset.mem_univ _, rfl⟩
    obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
    have ha_mem : step (f pair.1).σ (proj x) ∈ A := by
      have hm : step (f pair.1).σ (proj x) ∈ Finset.univ.image (fun i => step (f i).σ (proj x)) :=
        Finset.mem_image.mpr ⟨pair.1, Finset.mem_univ _, rfl⟩
      rwa [hf (proj x)] at hm
    refine ⟨(step (f pair.1).σ (proj x), j), ⟨ha_mem, Finset.mem_range.mp hj⟩, hjeq⟩
  · rintro ⟨⟨a, j⟩, ⟨ha, hj⟩, rfl⟩
    rw [← hf (proj x)] at ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    have hmem : (((step (f i).σ (proj x)).val + j * q : ℕ) : Fin (p * q)) ∈
        Finset.univ.image (fun j' => step (g i j').σ x) := by
      rw [hg i x]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
    refine ⟨Fin.cast hcard.symm (finProdFinEquiv (i, j')), ?_⟩
    simpa using hj'

/-! ### Symmetric coset subset `U ⊆ Fin q` of arbitrary size `1 ≤ t ≤ q - 1` -/

/-- For odd `q`, `r : Fin q`, and `1 ≤ t < q`, there exists a subset `U : Finset (Fin q)`
    of cardinality `t` invariant under the reflection `y ↦ -y - r`. -/
private lemma exists_sym_cosets {q : ℕ} [NeZero q] (hq_odd : q % 2 = 1) (r : Fin q)
    (t : ℕ) (ht_lo : 1 ≤ t) (ht_hi : t < q) :
    ∃ U : Finset (Fin q), U.card = t ∧ ∀ y : Fin q, y ∈ U ↔ (-y - r) ∈ U := by
  have hq_pos : 0 < q := by omega
  -- `2` is invertible mod `q` (since `q` is odd), so `y ↦ -y - r` has a unique fixed point `c`.
  let inv2 : Fin q := (((q + 1) / 2 : ℕ) : Fin q)
  have h2inv : (2 : Fin q) * inv2 = 1 := fin_two_mul_inv2 hq_odd (by omega)
  let c : Fin q := -r * inv2
  have hc_fix : -c - r = c := by
    have h2c : (2 : Fin q) * c = -r := by
      dsimp [c]; rw [mul_comm (-r), ← mul_assoc, h2inv, one_mul]
    linear_combination -h2c
  -- Reflection `y ↦ -y - r` maps `c + j` to `c - j`!
  have hrefl : ∀ j : Fin q, -(c + j) - r = c - j := by
    intro j
    linear_combination hc_fix
  -- Take `m = t / 2` pairs `{c + j, c - j}` for `1 ≤ j ≤ m`, plus `{c}` if `t` is odd!
  let m := t / 2
  have hm : 2 * m < q := by omega
  let pairs : Finset (Fin q) :=
    (Finset.Icc 1 m).biUnion (fun j => {c + (j : Fin q), c - (j : Fin q)})
  have hpair_disj : ∀ j ∈ Finset.Icc 1 m, c + (j : Fin q) ≠ c - (j : Fin q) := by
    intro j hj heq
    simp only [Finset.mem_Icc] at hj
    have h2j : ((2 * j : ℕ) : Fin q) = 0 := by push_cast; linear_combination heq
    have hval := congrArg Fin.val h2j
    simp only [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 2 * j < q)] at hval
    omega
  have hpair_ne_c : ∀ j ∈ Finset.Icc 1 m, c ∉ ({c + (j : Fin q), c - (j : Fin q)} : Finset (Fin q)) := by
    intro j hj hmem
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · have hj0 : (j : Fin q) = 0 := by linear_combination -h1
      have hval := congrArg Fin.val hj0
      simp only [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (by omega : j < q)] at hval
      omega
    · have hj0 : (j : Fin q) = 0 := by linear_combination h2
      have hval := congrArg Fin.val hj0
      simp only [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (by omega : j < q)] at hval
      omega
  have hpairwise : Set.PairwiseDisjoint (Finset.Icc 1 m : Set ℕ)
      (fun j => ({c + (j : Fin q), c - (j : Fin q)} : Finset (Fin q))) := by
    intro j1 hj1 j2 hj2 hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj1 hj2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    have hlt1 : j1 < q := by omega
    have hlt2 : j2 < q := by omega
    have hsum_lt : j1 + j2 < q := by omega
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · have heq : (j1 : Fin q) = (j2 : Fin q) := by linear_combination h
      have hv := congrArg Fin.val heq
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      exact hne hv
    · have heq : ((j1 + j2 : ℕ) : Fin q) = 0 := by push_cast; linear_combination h
      have hv := congrArg Fin.val heq
      simp only [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt hsum_lt] at hv
      omega
    · have heq : ((j1 + j2 : ℕ) : Fin q) = 0 := by push_cast; linear_combination -h
      have hv := congrArg Fin.val heq
      simp only [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt hsum_lt] at hv
      omega
    · have heq : (j1 : Fin q) = (j2 : Fin q) := by linear_combination -h
      have hv := congrArg Fin.val heq
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      exact hne hv
  have hpairs_card : pairs.card = 2 * m := by
    rw [Finset.card_biUnion hpairwise]
    have hsum : ∑ j ∈ Finset.Icc 1 m, ({c + (j : Fin q), c - (j : Fin q)} : Finset (Fin q)).card =
        ∑ _j ∈ Finset.Icc 1 m, 2 := by
      refine Finset.sum_congr rfl fun j hj => Finset.card_pair (hpair_disj j hj)
    rw [hsum, Finset.sum_const, Nat.card_Icc, smul_eq_mul]; omega
  have hpairs_inv : ∀ y, y ∈ pairs ↔ (-y - r) ∈ pairs := by
    have hone : ∀ y, y ∈ pairs → (-y - r) ∈ pairs := by
      intro y hy
      simp only [pairs, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      obtain ⟨j, hj, rfl | rfl⟩ := hy
      · refine ⟨j, hj, Or.inr (hrefl (j : Fin q))⟩
      · refine ⟨j, hj, Or.inl ?_⟩
        have := hrefl (-(j : Fin q))
        simpa [sub_eq_add_neg] using this
    intro y
    refine ⟨hone y, fun h => ?_⟩
    have := hone (-y - r) h
    have hrr : -(-y - r) - r = y := by ring
    rwa [hrr] at this
  have hc_not_in : c ∉ pairs := by
    simp only [pairs, Finset.mem_biUnion]
    rintro ⟨j, hj, hmem⟩
    exact hpair_ne_c j hj hmem
  by_cases ht_odd : t % 2 = 1
  · refine ⟨insert c pairs, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hc_not_in, hpairs_card]; omega
    · intro y
      simp only [Finset.mem_insert]
      rw [hpairs_inv y]
      constructor
      · rintro (rfl | hy); exact Or.inl hc_fix; exact Or.inr hy
      · rintro (h | hy)
        · left; linear_combination hc_fix - h
        · right; exact hy
  · refine ⟨pairs, ?_, hpairs_inv⟩
    rw [hpairs_card]; omega

/-! ### 2-step coset-swap decomposition for `{u, v}` with `q ∣ (v - u)` -/

private lemma StepDecomp.pair_2step {p q : ℕ} [NeZero (p * q)] [NeZero q]
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hq_odd : q % 2 = 1) (hq_ge : 5 ≤ q)
    (u v : ℕ) (hu_lt : u < p * q) (hv_lt : v < p * q)
    (hcop_uq : Nat.Coprime u q)
    (hdvd_diff : q ∣ (if u ≤ v then v - u else u - v))
    (hndvd_p : ¬(p ∣ ((if u ≤ v then v - u else u - v) / q))) :
    StepDecomp (p * q) {((u : Fin (p * q))), ((v : Fin (p * q)))} := by
  -- WLOG `u < v` (if `v < u`, swap them; `u ≠ v` since `p ∤ diff / q`).
  have huv_ne : u ≠ v := by
    intro h; subst h; simp at hndvd_p
  suffices hordered : ∀ u' v' : ℕ, u' < v' → v' < p * q → Nat.Coprime u' q →
      q ∣ (v' - u') → ¬(p ∣ ((v' - u') / q)) →
      StepDecomp (p * q) {((u' : Fin (p * q))), ((v' : Fin (p * q)))} by
    rcases lt_or_gt_of_ne huv_ne with hlt | hgt
    · rw [if_pos (le_of_lt hlt)] at hdvd_diff hndvd_p
      exact hordered u v hlt hv_lt hcop_uq hdvd_diff hndvd_p
    · rw [if_neg (not_le.mpr hgt)] at hdvd_diff hndvd_p
      have hcop_vq : Nat.Coprime v q := by
        have hu_eq : u = v + (u - v) := by omega
        rw [hu_eq] at hcop_uq
        obtain ⟨d, hd⟩ := hdvd_diff
        rw [hd] at hcop_uq
        simpa [Nat.coprime_add_mul_right_left] using hcop_uq
      have hset : ({((u : Fin (p * q))), ((v : Fin (p * q)))} : Finset (Fin (p * q))) =
          {((v : Fin (p * q))), ((u : Fin (p * q)))} := Finset.pair_comm _ _
      rw [hset]
      exact hordered v u hgt hu_lt hcop_vq hdvd_diff hndvd_p
  intro u v huv hv_lt hcop_uq hdvd_diff hndvd_p
  have hu_lt : u < p * q := lt_trans huv hv_lt
  have hne_fin : (u : Fin (p * q)) ≠ (v : Fin (p * q)) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hv_lt] at hv
    omega
  let d := (v - u) / q
  have hvu : v = u + d * q := by
    have hmul : d * q = v - u := Nat.div_mul_cancel hdvd_diff
    omega
  -- Choose `t ∈ {1, 2, 3}` such that `¬(p ∣ (u + t * d))` and `¬(p ∣ (v - t * d))` (i.e. `¬(p ∣ (u + (q - t) * d))`).
  -- Actually `v = u + d * q`, so `q * v - t * (v - u) = q * (v - t * d)`? Careful: `t * d` could exceed `v` in `ℕ`!
  -- Exact sum in `ℕ` for `α` (`v` on `U`, `u` off `U`): `(q - t) * u + t * v = q * u + t * d * q = (u + t * d) * q`!
  -- Exact sum in `ℕ` for `β` (`u` on `U`, `v` off `U`): `t * u + (q - t) * v = q * u + (q - t) * d * q = (u + (q - t) * d) * q`!
  have ht_exists : ∃ t ∈ ({1, 2, 3} : Finset ℕ),
      ¬(p ∣ (u + t * d)) ∧ ¬(p ∣ (u + (q - t) * d)) := by
    by_contra hall
    push_neg at hall
    -- Among `t ∈ {1, 2, 3}`, at most one `t` can have `p ∣ u + t * d`, and at most one `t` can have `p ∣ u + (q - t) * d`!
    have huniq1 : ∀ t1 t2 : ℕ, t1 ∈ ({1, 2, 3} : Finset ℕ) → t2 ∈ ({1, 2, 3} : Finset ℕ) →
        p ∣ (u + t1 * d) → p ∣ (u + t2 * d) → t1 = t2 := by
      intro t1 t2 ht1 ht2 h1 h2
      by_contra hne
      have hd_mul : p ∣ (if t1 < t2 then t2 - t1 else t1 - t2) * d := by
        split_ifs with hlt
        · have : (u + t1 * d) + (t2 - t1) * d = u + t2 * d := by zify [le_of_lt hlt]; ring
          exact (Nat.dvd_add_right h1).mp (this ▸ h2)
        · have hle : t2 ≤ t1 := by omega
          have : (u + t2 * d) + (t1 - t2) * d = u + t1 * d := by zify [hle]; ring
          exact (Nat.dvd_add_right h2).mp (this ▸ h1)
      rcases hp.dvd_mul.mp hd_mul with ha | hb
      · have hpos : 0 < (if t1 < t2 then t2 - t1 else t1 - t2) := by split_ifs <;> omega
        have hle := Nat.le_of_dvd hpos ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
        split_ifs at hle <;> omega
      · exact hndvd_p hb
    have huniq2 : ∀ t1 t2 : ℕ, t1 ∈ ({1, 2, 3} : Finset ℕ) → t2 ∈ ({1, 2, 3} : Finset ℕ) →
        p ∣ (u + (q - t1) * d) → p ∣ (u + (q - t2) * d) → t1 = t2 := by
      intro t1 t2 ht1 ht2 h1 h2
      by_contra hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
      have hd_mul : p ∣ (if t1 < t2 then t2 - t1 else t1 - t2) * d := by
        split_ifs with hlt
        · have : (u + (q - t2) * d) + (t2 - t1) * d = u + (q - t1) * d := by
            zify [show t1 ≤ q by omega, show t2 ≤ q by omega, le_of_lt hlt]; ring
          exact (Nat.dvd_add_right h2).mp (this ▸ h1)
        · have hle : t2 ≤ t1 := by omega
          have : (u + (q - t1) * d) + (t1 - t2) * d = u + (q - t2) * d := by
            zify [show t1 ≤ q by omega, show t2 ≤ q by omega, hle]; ring
          exact (Nat.dvd_add_right h1).mp (this ▸ h2)
      rcases hp.dvd_mul.mp hd_mul with ha | hb
      · have hpos : 0 < (if t1 < t2 then t2 - t1 else t1 - t2) := by split_ifs <;> omega
        have hle := Nat.le_of_dvd hpos ha
        split_ifs at hle <;> omega
      · exact hndvd_p hb
    have h1 := hall 1 (by simp)
    have h2 := hall 2 (by simp)
    have h3 := hall 3 (by simp)
    by_cases a1 : p ∣ (u + 1 * d)
    · have na2 : ¬(p ∣ (u + 2 * d)) := fun ha2 => by have := huniq1 1 2 (by simp) (by simp) a1 ha2; omega
      have na3 : ¬(p ∣ (u + 3 * d)) := fun ha3 => by have := huniq1 1 3 (by simp) (by simp) a1 ha3; omega
      have := huniq2 2 3 (by simp) (by simp) (h2 na2) (h3 na3); omega
    · by_cases a2 : p ∣ (u + 2 * d)
      · have na3 : ¬(p ∣ (u + 3 * d)) := fun ha3 => by have := huniq1 2 3 (by simp) (by simp) a2 ha3; omega
        have := huniq2 1 3 (by simp) (by simp) (h1 a1) (h3 na3); omega
      · have := huniq2 1 2 (by simp) (by simp) (h1 a1) (h2 a2); omega
  obtain ⟨t, ht_mem, ht_a, ht_b⟩ := ht_exists
  have ht_lo : 1 ≤ t := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem; omega
  have ht_hi : t < q := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem; omega
  obtain ⟨U, hU_card, hU_inv⟩ := exists_sym_cosets hq_odd (u : Fin q) t ht_lo ht_hi
  -- Define `s1` (`v` on `U`, `u` off `U`) and `s2` (`u` on `U`, `v` off `U`).
  let st1 (y : Fin q) : ℕ := if y ∈ U then v else u
  let st2 (y : Fin q) : ℕ := if y ∈ U then u else v
  let σ1 (x : Fin (p * q)) : Fin (p * q) := -x - (st1 (proj x) : Fin (p * q))
  let σ2 (x : Fin (p * q)) : Fin (p * q) := -x - (st2 (proj x) : Fin (p * q))
  have hv_mod_q : (v : Fin q) = (u : Fin q) := by
    apply Fin.ext; simp only [Fin.val_natCast, hvu, Nat.add_mul_mod_self_right]
  have hst_mod : ∀ y, (st1 y : Fin q) = (u : Fin q) ∧ (st2 y : Fin q) = (u : Fin q) := by
    intro y; dsimp [st1, st2]; split_ifs <;> simp [hv_mod_q]
  have hproj_σ : ∀ x, proj (σ1 x) = -proj x - (u : Fin q) ∧ proj (σ2 x) = -proj x - (u : Fin q) := by
    intro x
    have h1 : proj (p := p) (q := q) (st1 (proj x) : Fin (p * q)) = (u : Fin q) := by
      rw [← (hst_mod (proj x)).1]; apply Fin.ext
      simp [proj, Nat.mod_mod_of_dvd _ (dvd_mul_left q p)]
    have h2 : proj (p := p) (q := q) (st2 (proj x) : Fin (p * q)) = (u : Fin q) := by
      rw [← (hst_mod (proj x)).2]; apply Fin.ext
      simp [proj, Nat.mod_mod_of_dvd _ (dvd_mul_left q p)]
    exact ⟨by dsimp [σ1]; rw [proj_sub, proj_neg, h1], by dsimp [σ2]; rw [proj_sub, proj_neg, h2]⟩
  have hinv1 : ∀ x, σ1 (σ1 x) = x := by
    intro x; dsimp [σ1]
    have hp1 := (hproj_σ x).1
    dsimp [st1]; rw [hp1]; simp [← hU_inv]
  have hinv2 : ∀ x, σ2 (σ2 x) = x := by
    intro x; dsimp [σ2]
    have hp2 := (hproj_σ x).2
    dsimp [st2]; rw [hp2]; simp [← hU_inv]
  -- Base `q`-cycle on `Fin q`: `Fbar y = y + (u : Fin q)`!
  let Cbar : APCycle q :=
    ⟨fun y => -y - (u : Fin q), fun y => by ring, by
      have hF : (fun y : Fin q => -(-y - (u : Fin q))) = (fun y => y + (u : Fin q)) := by funext y; ring
      rw [hF]
      apply ham_of_transitive (fun y => y + (u : Fin q)) (add_left_injective _) 0
      intro y
      have hiter : ∀ n : ℕ, (fun z : Fin q => z + (u : Fin q))^[n] 0 = (n : Fin q) * (u : Fin q) := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring
      obtain ⟨w, hw⟩ := exists_mod_inv hcop_uq (by omega : 1 < q)
      refine ⟨y.val * w, ?_⟩
      rw [hiter]
      apply Fin.ext
      rw [Fin.val_mul, Fin.val_natCast, Fin.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod,
        mul_assoc, Nat.mul_mod, show (w * u) % q = 1 by rw [mul_comm]; exact hw,
        mul_one, Nat.mod_mod_of_dvd _ dvd_rfl, Nat.mod_eq_of_lt y.isLt]⟩
  have hFbar : ∀ y : Fin q, -Cbar.σ y = y + (u : Fin q) := fun y => by dsimp [Cbar]; ring
  have hham1 : ∀ x, ∃ s : Fin (p * q), (fun y => -σ1 y)^[s.val] 0 = x := by
    have hF1 : (fun y => -σ1 y) = (fun y => y + (st1 (proj y) : Fin (p * q))) := by funext y; dsimp [σ1]; ring
    rw [hF1]
    have hsum1 : ∑ y : Fin q, st1 y = (u + t * d) * q := by
      dsimp [st1]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have h1 : (Finset.univ.filter (· ∈ U)).card = t := by
        rw [← hU_card]; congr 1; ext y; simp
      have h2 : (Finset.univ.filter (· ∉ U)).card = q - t := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q))) (p := (· ∈ U))
        rw [h1, Finset.card_univ, Fintype.card_fin] at this; omega
      rw [h1, h2, hvu]
      zify [le_of_lt ht_hi]; ring
    apply ham_of_proj_shift hp _
      (by rw [← hF1]; exact (neg_comp_inv_bijective σ1 hinv1).1)
      (fun y => -Cbar.σ y)
      (fun y => by rw [proj_add_natCast, hFbar, (hst_mod (proj y)).1])
      (fun y => by obtain ⟨s, hs⟩ := Cbar.ham y; exact ⟨s.val, hs⟩)
      (u + t * d) ht_a
    intro x
    rw [iter_q_of_proj_step st1 (fun y => -Cbar.σ y) (fun y => by rw [hFbar, (hst_mod y).1]) Cbar.orbit_bijective_from x, hsum1]
  have hham2 : ∀ x, ∃ s : Fin (p * q), (fun y => -σ2 y)^[s.val] 0 = x := by
    have hF2 : (fun y => -σ2 y) = (fun y => y + (st2 (proj y) : Fin (p * q))) := by funext y; dsimp [σ2]; ring
    rw [hF2]
    have hsum2 : ∑ y : Fin q, st2 y = (u + (q - t) * d) * q := by
      dsimp [st2]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have h1 : (Finset.univ.filter (· ∈ U)).card = t := by
        rw [← hU_card]; congr 1; ext y; simp
      have h2 : (Finset.univ.filter (· ∉ U)).card = q - t := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q))) (p := (· ∈ U))
        rw [h1, Finset.card_univ, Fintype.card_fin] at this; omega
      rw [h1, h2, hvu]
      zify [le_of_lt ht_hi]; ring
    apply ham_of_proj_shift hp _
      (by rw [← hF2]; exact (neg_comp_inv_bijective σ2 hinv2).1)
      (fun y => -Cbar.σ y)
      (fun y => by rw [proj_add_natCast, hFbar, (hst_mod (proj y)).2])
      (fun y => by obtain ⟨s, hs⟩ := Cbar.ham y; exact ⟨s.val, hs⟩)
      (u + (q - t) * d) ht_b
    intro x
    rw [iter_q_of_proj_step st2 (fun y => -Cbar.σ y) (fun y => by rw [hFbar, (hst_mod y).2]) Cbar.orbit_bijective_from x, hsum2]
  have hcard : ({(u : Fin (p * q)), (v : Fin (p * q))} : Finset (Fin (p * q))).card = 2 :=
    Finset.card_pair hne_fin
  refine ⟨fun idx => if (Fin.cast hcard idx).val = 0 then ⟨σ1, hinv1, hham1⟩ else ⟨σ2, hinv2, hham2⟩, ?_⟩
  intro x
  have hst1 : step σ1 x = (st1 (proj x) : Fin (p * q)) := by dsimp [step, σ1]; ring
  have hst2 : step σ2 x = (st2 (proj x) : Fin (p * q)) := by dsimp [step, σ2]; ring
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  by_cases hxU : proj x ∈ U
  · constructor
    · rintro ⟨idx, rfl⟩
      split_ifs
      · right; rw [hst1]; simp [st1, hxU]
      · left; rw [hst2]; simp [st2, hxU]
    · rintro (rfl | rfl)
      · refine ⟨Fin.cast hcard.symm ⟨1, by omega⟩, ?_⟩
        simp [hst2, st2, hxU]
      · refine ⟨Fin.cast hcard.symm ⟨0, by omega⟩, ?_⟩
        simp [hst1, st1, hxU]
  · constructor
    · rintro ⟨idx, rfl⟩
      split_ifs
      · left; rw [hst1]; simp [st1, hxU]
      · right; rw [hst2]; simp [st2, hxU]
    · rintro (rfl | rfl)
      · refine ⟨Fin.cast hcard.symm ⟨0, by omega⟩, ?_⟩
        simp [hst1, st1, hxU]
      · refine ⟨Fin.cast hcard.symm ⟨1, by omega⟩, ?_⟩
        simp [hst2, st2, hxU]

/-! ### 3-step triple decomposition `{j*q, a*q + r, b*q + r}` via the loop-path `P₀` -/

private lemma StepDecomp.triple_3step {p q : ℕ} [NeZero (p * q)] [NeZero q]
    (hp : Nat.Prime p) (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hpq_le : p ≤ q)
    (hcop_pm1 : Nat.Coprime (p - 1) q)
    (j a b : ℕ) (hj_lo : 1 ≤ j) (hj_hi : j < p)
    (ha_lo : 1 ≤ a) (hb_hi : b < p) (hab : a < b)
    (r : ℕ) (hr_lt : r < q) (hcop_rq : Nat.Coprime r q)
    (u v : ℕ) (hu_lt : u < p * q) (hv_lt : v < p * q)
    (hu_eq : u = a * q + r ∨ u + r = a * q)
    (hv_eq : v = b * q + r ∨ v + r = b * q)
    (hsame_sign : (u = a * q + r ∧ v = b * q + r) ∨ (u + r = a * q ∧ v + r = b * q))
    (halpha_ndvd : ¬((p : ℤ) ∣
      if u = a * q + r then (q : ℤ) * ((a : ℤ) + b - j) + 2 * (r : ℤ)
      else (q : ℤ) * ((a : ℤ) + b - j) - 2 * (r : ℤ))) :
    StepDecomp (p * q) {(((j * q : ℕ) : Fin (p * q))), ((u : Fin (p * q))), ((v : Fin (p * q)))} := by
  have hp_pos : 0 < p := hp.pos
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hq_pos : 0 < q := by omega
  have hba_pos : 0 < b - a := by omega
  have hba_lt : b - a < p := by omega
  have hvu : v = u + (b - a) * q := by
    rcases hsame_sign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · zify [le_of_lt hab]; linarith
    · zify [le_of_lt hab]; linarith
  have hjq_lt : j * q < p * q := Nat.mul_lt_mul_of_pos_right hj_hi hq_pos
  -- Represent `r_signed : Fin q` (`= u mod q = v mod q`) and check `r_signed` is coprime to `q`.
  let r_mod : ℕ := u % q
  have hr_cop : Nat.Coprime r_mod q := by
    rcases hsame_sign with ⟨h1, _⟩ | ⟨h1, _⟩
    · have : r_mod = r := by dsimp [r_mod]; rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      rw [this]; exact hcop_rq
    · have hr_pos : 0 < r := by
        by_contra h0; have : r = 0 := by omega
        rw [this] at hcop_rq; simp at hcop_rq; omega
      have : r_mod = q - r := by
        dsimp [r_mod]
        have hu' : u = (a - 1) * q + (q - r) := by zify [ha_lo, le_of_lt hr_lt]; linarith
        rw [hu', Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [this]
      exact coprime_sub_self_q (le_of_lt hr_lt) hcop_rq
  -- Note `u, v, j*q` are pairwise distinct in `Fin (p * q)`:
  have hne_ju : ((j * q : ℕ) : Fin (p * q)) ≠ (u : Fin (p * q)) := by
    intro h
    have h1 := congrArg proj h
    rw [proj_mul_q j] at h1
    have hu0 : r_mod = 0 := by
      have := congrArg Fin.val h1.symm
      simp only [proj, Fin.val_natCast, Fin.val_zero, Nat.mod_mod_of_dvd _ (dvd_mul_left q p)] at this
      exact this
    rw [hu0] at hr_cop; simp at hr_cop; omega
  have hne_jv : ((j * q : ℕ) : Fin (p * q)) ≠ (v : Fin (p * q)) := by
    intro h
    have h1 := congrArg proj h
    have hv_p : proj (p := p) (q := q) (v : Fin (p * q)) = proj (u : Fin (p * q)) := by
      apply Fin.ext
      simp only [proj, Fin.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_left q p), hvu, Nat.add_mul_mod_self_right]
    rw [proj_mul_q j, hv_p] at h1
    have hu0 : r_mod = 0 := by
      have := congrArg Fin.val h1.symm
      simp only [proj, Fin.val_natCast, Fin.val_zero, Nat.mod_mod_of_dvd _ (dvd_mul_left q p)] at this
      exact this
    rw [hu0] at hr_cop; simp at hr_cop; omega
  have hne_uv : (u : Fin (p * q)) ≠ (v : Fin (p * q)) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hv_lt] at hv
    have : 0 < (b - a) * q := Nat.mul_pos hba_pos hq_pos
    omega
  -- Solve `u + t * (b - a) ≡ j * q (mod p)` for `t ∈ {1, ..., q - 1}`!
  have hba_cop : Nat.Coprime (b - a) p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hba_pos hba_lt)).symm
  obtain ⟨inv_ba, hinv_ba⟩ := exists_mod_inv hba_cop hp.one_lt
  let target : ℕ := (j * q % p + p - u % p) % p
  let t0 : ℕ := (target * inv_ba) % p
  have ht0_congr : (u + t0 * (b - a)) % p = (j * q) % p := by
    dsimp [t0, target]
    have hlt1 : u % p < p := Nat.mod_lt _ hp_pos
    have hlt2 : (j * q) % p < p := Nat.mod_lt _ hp_pos
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd _ dvd_rfl,
      ← Nat.mul_mod, mul_assoc, Nat.mul_mod, show (inv_ba * (b - a)) % p = 1 by rw [mul_comm]; exact hinv_ba,
      mul_one, Nat.mod_mod_of_dvd _ dvd_rfl, Nat.mod_mod_of_dvd _ dvd_rfl,
      Nat.add_mod_mod, show u % p + ((j * q) % p + p - u % p) = (j * q) % p + p by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
  -- If `t0 = 0`, we must have `p < q` (because if `p = q` then `u ≡ 0 (mod p)`, impossible since `gcd(r_mod, q) = 1`!), so take `t = p`.
  let t : ℕ := if t0 = 0 then p else t0
  have ht_lo : 1 ≤ t := by
    dsimp [t]; split_ifs with h0
    · exact hp.one_le
    · omega
  have ht_hi : t < q := by
    dsimp [t]; split_ifs with h0
    · by_contra hge
      have hpq_eq : p = q := by omega
      rw [h0, zero_mul, add_zero] at ht0_congr
      rw [hpq_eq] at ht0_congr
      have hu0 : u % q = 0 := by simpa using ht0_congr
      change r_mod = 0 at hu0
      rw [hu0] at hr_cop; simp at hr_cop; omega
    · have : t0 < p := Nat.mod_lt _ hp_pos
      omega
  have ht_congr : (u + t * (b - a)) % p = (j * q) % p := by
    dsimp [t]; split_ifs with h0
    · rw [h0, zero_mul, add_zero] at ht0_congr
      rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod_of_dvd _ dvd_rfl, ht0_congr]
    · exact ht0_congr
  -- Check `alpha` shift `u + (q - t) * (b - a)` is NOT divisible by `p`!
  have halpha_ndvd_nat : ¬(p ∣ (u + (q - t) * (b - a))) := by
    intro hdvd
    -- In `ℤ`, `u + (q - t)*(b - a) = 2*u + q*(b - a) - (u + t*(b - a))`
    -- and `u + t*(b - a) ≡ j*q (mod p)`, so
    -- `u + (q - t)*(b - a) ≡ 2*u + q*(b - a) - j*q = q*(a + b - j) ± 2*r (mod p)`!
    have hZ_congr : (p : ℤ) ∣ (((u : ℤ) + (t : ℤ) * ((b : ℤ) - a)) - (j : ℤ) * q) := by
      rw [← Int.modEq_iff_dvd]
      have hcast : ((u + t * (b - a) : ℕ) : ℤ) ≡ ((j * q : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
        Int.natCast_modEq_iff.mpr ht_congr
      simpa [Nat.cast_sub (le_of_lt hab)] using hcast.symm
    have hZ_hdvd : (p : ℤ) ∣ ((u : ℤ) + ((q : ℤ) - t) * ((b : ℤ) - a)) := by
      have : ((u + (q - t) * (b - a) : ℕ) : ℤ) = (u : ℤ) + ((q : ℤ) - t) * ((b : ℤ) - a) := by
        zify [le_of_lt ht_hi, le_of_lt hab]
      rw [← this]; exact_mod_cast hdvd
    have hZ_sum : (p : ℤ) ∣ (2 * (u : ℤ) + (q : ℤ) * ((b : ℤ) - a - j)) := by
      have hid : 2 * (u : ℤ) + (q : ℤ) * ((b : ℤ) - a - j) =
          ((u : ℤ) + ((q : ℤ) - t) * ((b : ℤ) - a)) +
          (((u : ℤ) + (t : ℤ) * ((b : ℤ) - a)) - (j : ℤ) * q) := by ring
      rw [hid]; exact dvd_add hZ_hdvd hZ_congr
    rcases hsame_sign with ⟨hu1, _⟩ | ⟨hu1, _⟩
    · rw [if_pos hu1] at halpha_ndvd
      have hid : (q : ℤ) * ((a : ℤ) + b - j) + 2 * (r : ℤ) =
          2 * (u : ℤ) + (q : ℤ) * ((b : ℤ) - a - j) := by
        have : (u : ℤ) = (a : ℤ) * q + r := by exact_mod_cast hu1
        rw [this]; ring
      rw [hid] at halpha_ndvd
      exact halpha_ndvd hZ_sum
    · have hne_pos : u ≠ a * q + r := by
        intro h
        have hr0 : r = 0 := by omega
        rw [hr0] at hcop_rq; simp at hcop_rq; omega
      rw [if_neg hne_pos] at halpha_ndvd
      have hid : (q : ℤ) * ((a : ℤ) + b - j) - 2 * (r : ℤ) =
          2 * (u : ℤ) + (q : ℤ) * ((b : ℤ) - a - j) := by
        have : (u : ℤ) + r = (a : ℤ) * q := by exact_mod_cast hu1
        linarith
      rw [hid] at halpha_ndvd
      exact halpha_ndvd hZ_sum
  -- Build symmetric `U ⊆ Fin q` of size `t`.
  obtain ⟨U, hU_card, hU_inv⟩ := exists_sym_cosets hq_odd (u : Fin q) t ht_lo ht_hi
  -- Define `alpha` (`u` on `U`, `v` off `U`), `tau` (`v` on `U`, `u` off `U`), `sig_s` (`j*q`).
  let stA (y : Fin q) : ℕ := if y ∈ U then u else v
  let stT (y : Fin q) : ℕ := if y ∈ U then v else u
  let α (x : Fin (p * q)) : Fin (p * q) := -x - (stA (proj x) : Fin (p * q))
  let τ (x : Fin (p * q)) : Fin (p * q) := -x - (stT (proj x) : Fin (p * q))
  let σs (x : Fin (p * q)) : Fin (p * q) := -x - ((j * q : ℕ) : Fin (p * q))
  have hv_mod_q : (v : Fin q) = (u : Fin q) := by
    apply Fin.ext; simp only [Fin.val_natCast, hvu, Nat.add_mul_mod_self_right]
  have hst_mod : ∀ y, (stA y : Fin q) = (u : Fin q) ∧ (stT y : Fin q) = (u : Fin q) := by
    intro y; dsimp [stA, stT]; split_ifs <;> simp [hv_mod_q]
  have hproj_ατ : ∀ x, proj (α x) = -proj x - (u : Fin q) ∧ proj (τ x) = -proj x - (u : Fin q) := by
    intro x
    have h1 : proj (p := p) (q := q) (stA (proj x) : Fin (p * q)) = (u : Fin q) := by
      rw [← (hst_mod (proj x)).1]; apply Fin.ext
      simp [proj, Nat.mod_mod_of_dvd _ (dvd_mul_left q p)]
    have h2 : proj (p := p) (q := q) (stT (proj x) : Fin (p * q)) = (u : Fin q) := by
      rw [← (hst_mod (proj x)).2]; apply Fin.ext
      simp [proj, Nat.mod_mod_of_dvd _ (dvd_mul_left q p)]
    exact ⟨by dsimp [α]; rw [proj_sub, proj_neg, h1], by dsimp [τ]; rw [proj_sub, proj_neg, h2]⟩
  have hα_inv : ∀ x, α (α x) = x := by
    intro x; dsimp [α]; rw [(hproj_ατ x).1]; dsimp [stA]; simp [← hU_inv]
  have hτ_inv : ∀ x, τ (τ x) = x := by
    intro x; dsimp [τ]; rw [(hproj_ατ x).2]; dsimp [stT]; simp [← hU_inv]
  have hσs_inv : ∀ x, σs (σs x) = x := by intro x; dsimp [σs]; ring
  -- Base `q`-cycle on `Fin q`: `y ↦ y + (u : Fin q)`.
  have hu_cop_q : Nat.Coprime u q := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
    exact hr_cop.gcd_eq_one
  let Cbar : APCycle q :=
    ⟨fun y => -y - (u : Fin q), fun y => by ring, by
      have hF : (fun y : Fin q => -(-y - (u : Fin q))) = (fun y => y + (u : Fin q)) := by funext y; ring
      rw [hF]
      apply ham_of_transitive (fun y => y + (u : Fin q)) (add_left_injective _) 0
      intro y
      have hiter : ∀ n : ℕ, (fun z : Fin q => z + (u : Fin q))^[n] 0 = (n : Fin q) * (u : Fin q) := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring
      obtain ⟨w, hw⟩ := exists_mod_inv hu_cop_q (by omega : 1 < q)
      refine ⟨y.val * w, ?_⟩
      rw [hiter]
      apply Fin.ext
      rw [Fin.val_mul, Fin.val_natCast, Fin.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod,
        mul_assoc, Nat.mul_mod, show (w * u) % q = 1 by rw [mul_comm]; exact hw,
        mul_one, Nat.mod_mod_of_dvd _ dvd_rfl, Nat.mod_eq_of_lt y.isLt]⟩
  have hFbar : ∀ y : Fin q, -Cbar.σ y = y + (u : Fin q) := fun y => by dsimp [Cbar]; ring
  -- 1. Prove `α` is a single `(p*q)`-cycle!
  have hα_ham : ∀ x, ∃ idx : Fin (p * q), (fun y => -α y)^[idx.val] 0 = x := by
    have hFA : (fun y => -α y) = (fun y => y + (stA (proj y) : Fin (p * q))) := by funext y; dsimp [α]; ring
    rw [hFA]
    have hsumA : ∑ y : Fin q, stA y = (u + (q - t) * (b - a)) * q := by
      dsimp [stA]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have h1 : (Finset.univ.filter (· ∈ U)).card = t := by
        rw [← hU_card]; congr 1; ext y; simp
      have h2 : (Finset.univ.filter (· ∉ U)).card = q - t := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q))) (p := (· ∈ U))
        rw [h1, Finset.card_univ, Fintype.card_fin] at this; omega
      rw [h1, h2, hvu]
      zify [le_of_lt ht_hi]; ring
    apply ham_of_proj_shift hp _
      (by rw [← hFA]; exact (neg_comp_inv_bijective α hα_inv).1)
      (fun y => -Cbar.σ y)
      (fun y => by rw [proj_add_natCast, hFbar, (hst_mod (proj y)).1])
      (fun y => by obtain ⟨idx, hidx⟩ := Cbar.ham y; exact ⟨idx.val, hidx⟩)
      (u + (q - t) * (b - a)) halpha_ndvd_nat
    intro x
    rw [iter_q_of_proj_step stA (fun y => -Cbar.σ y) (fun y => by rw [hFbar, (hst_mod y).1]) Cbar.orbit_bijective_from x, hsumA]
  -- 2. Prove `(τ ∘ σs)^[q] x = x` for all `x`!
  let Φ : Fin (p * q) → Fin (p * q) := fun x => τ (σs x)
  have hΦ_eq : ∀ x, Φ x = x + (((j * q : ℕ) : Fin (p * q)) - (stT (-proj x) : Fin (p * q))) := by
    intro x
    have hp_s : proj (σs x) = -proj x := by
      dsimp [σs]; rw [proj_sub, proj_neg, proj_mul_q j, sub_zero]
    dsimp [Φ, τ, σs]; rw [hp_s]; ring
  have hΦ_proj : ∀ x, proj (Φ x) = proj x - (u : Fin q) := by
    intro x
    rw [hΦ_eq, proj_add, proj_sub, proj_mul_q j]
    have h1 : proj (p := p) (q := q) (stT (-proj x) : Fin (p * q)) = (u : Fin q) := by
      rw [← (hst_mod (-proj x)).2]; apply Fin.ext
      simp [proj, Nat.mod_mod_of_dvd _ (dvd_mul_left q p)]
    rw [h1]; ring
  have hΦ_proj_iter : ∀ n x, proj (Φ^[n] x) = proj x - (n : Fin q) * (u : Fin q) := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [Function.iterate_succ_apply', hΦ_proj, ih]; push_cast; ring
  have hΦ_iter_q : ∀ x, Φ^[q] x = x := by
    intro x
    have hiter : ∀ n, Φ^[n] x =
        x + ((n : Fin (p * q)) * ((j * q : ℕ) : Fin (p * q)) -
          ∑ i ∈ Finset.range n, (stT (-(proj x - (i : Fin q) * (u : Fin q))) : Fin (p * q))) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', hΦ_eq, hΦ_proj_iter, ih, Finset.sum_range_succ]
        push_cast; ring
    rw [hiter q]
    have hbij_neg : Function.Bijective (fun i : Fin q => -(proj x - (i : Fin q) * (u : Fin q))) := by
      have hsurj : Function.Surjective (fun i : Fin q => -(proj x - (i : Fin q) * (u : Fin q))) := by
        intro y
        obtain ⟨w, hw⟩ := exists_mod_inv hu_cop_q (by omega : 1 < q)
        let target_q : Fin q := y + proj x
        refine ⟨((target_q.val * w : ℕ) : Fin q), ?_⟩
        have hmul : ((target_q.val * w : ℕ) : Fin q) * (u : Fin q) = target_q := by
          apply Fin.ext
          rw [Fin.val_mul, Fin.val_natCast, Fin.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod,
            mul_assoc, Nat.mul_mod, show (w * u) % q = 1 by rw [mul_comm]; exact hw,
            mul_one, Nat.mod_mod_of_dvd _ dvd_rfl, Nat.mod_eq_of_lt target_q.isLt]
        dsimp
        rw [hmul]; dsimp [target_q]; ring
      exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    have hsum_eq : ∑ i ∈ Finset.range q, (stT (-(proj x - (i : Fin q) * (u : Fin q))) : Fin (p * q)) =
        (((∑ y : Fin q, stT y : ℕ) : Fin (p * q))) := by
      rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (stT (-(proj x - (i : Fin q) * (u : Fin q))) : Fin (p * q))) q]
      exact Fintype.sum_bijective (fun i : Fin q => -(proj x - (i : Fin q) * (u : Fin q))) hbij_neg
        (fun i : Fin q => (stT (-(proj x - (i.val : Fin q) * (u : Fin q))) : Fin (p * q)))
        (fun y : Fin q => (stT y : Fin (p * q)))
        (fun i => by simp [Fin.natCast_eq_zero])
    rw [hsum_eq]
    have hsumT : ∑ y : Fin q, stT y = (u + t * (b - a)) * q := by
      dsimp [stT]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have h1 : (Finset.univ.filter (· ∈ U)).card = t := by
        rw [← hU_card]; congr 1; ext y; simp
      have h2 : (Finset.univ.filter (· ∉ U)).card = q - t := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q))) (p := (· ∈ U))
        rw [h1, Finset.card_univ, Fintype.card_fin] at this; omega
      rw [h1, h2, hvu]
      zify [le_of_lt ht_hi]; ring
    rw [hsumT]
    have hzero : (q : Fin (p * q)) * ((j * q : ℕ) : Fin (p * q)) = (((u + t * (b - a)) * q : ℕ) : Fin (p * q)) := by
      apply Fin.ext
      rw [Fin.val_mul, Fin.val_natCast, Fin.val_natCast, Fin.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod]
      rw [show q * (j * q) = (j * q) * q by ring]
      rw [Nat.mul_mod_mul_right q (j * q) p, Nat.mul_mod_mul_right q (u + t * (b - a)) p, ht_congr]
    rw [hzero, sub_self, add_zero]
  -- 3. Build the unique loop-path `P₀` starting from the fixed point `x_s` of `σs`!
  let inv2_k : Fin (p * q) := ((((p * q + 1) / 2 : ℕ) : Fin (p * q)))
  have hkq_odd : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hp_odd, hq_odd]
  have h2inv_k : (2 : Fin (p * q)) * inv2_k = 1 := fin_two_mul_inv2 hkq_odd (by nlinarith [hp.two_le])
  let xs : Fin (p * q) := -((j * q : ℕ) : Fin (p * q)) * inv2_k
  have hxs_fix : σs xs = xs := by
    have h2xs : (2 : Fin (p * q)) * xs = -((j * q : ℕ) : Fin (p * q)) := by
      dsimp [xs]; rw [mul_comm (-((j * q : ℕ) : Fin (p * q))), ← mul_assoc, h2inv_k, one_mul]
    dsimp [σs]; linear_combination -h2xs
  -- `n : Fin q ↦ proj (Φ^[n.val] xs)` is a bijection `Fin q ≃ Fin q`!
  have hΦxs_proj_bij : Function.Bijective (fun n : Fin q => proj (Φ^[n.val] xs)) := by
    have hsurj : Function.Surjective (fun n : Fin q => proj (Φ^[n.val] xs)) := by
      intro c
      obtain ⟨w, hw⟩ := exists_mod_inv hu_cop_q (by omega : 1 < q)
      let diff : Fin q := proj xs - c
      refine ⟨((diff.val * w : ℕ) : Fin q), ?_⟩
      dsimp
      rw [hΦ_proj_iter]
      have hmul : (((diff.val * w % q : ℕ) : Fin q)) * (u : Fin q) = diff := by
        apply Fin.ext
        rw [Fin.val_mul, Fin.val_natCast, Fin.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod,
          Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, show (w * u) % q = 1 by rw [mul_comm]; exact hw,
          mul_one, Nat.mod_mod_of_dvd _ dvd_rfl, Nat.mod_eq_of_lt diff.isLt]
      rw [hmul]; dsimp [diff]; ring
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  let eP : Fin q ≃ Fin q := Equiv.ofBijective (fun n : Fin q => proj (Φ^[n.val] xs)) hΦxs_proj_bij
  let pvert (c : Fin q) : Fin (p * q) := Φ^[(eP.symm c).val] xs
  have hpvert_proj : ∀ c : Fin q, proj (pvert c) = c := by
    intro c
    change eP (eP.symm c) = c
    exact eP.apply_symm_apply c
  let P0 : Finset (Fin (p * q)) := Finset.univ.image pvert
  have hmem_P0_iff : ∀ x : Fin (p * q), x ∈ P0 ↔ x = pvert (proj x) := by
    intro x
    constructor
    · intro hx
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      rw [hpvert_proj]
    · intro hx
      rw [hx]; exact Finset.mem_image.mpr ⟨proj x, Finset.mem_univ _, rfl⟩
  have hΦ_mod : ∀ n : ℕ, Φ^[n] xs = Φ^[n % q] xs := by
    intro n
    have hmul : ∀ m, Φ^[m * q] xs = xs := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hΦ_iter_q, ih]
    have hdiv : n = n % q + (n / q) * q := by
      rw [add_comm, mul_comm]; exact (Nat.div_add_mod n q).symm
    conv_lhs => rw [hdiv, Function.iterate_add_apply, hmul]
  have hΦ_mem_P0 : ∀ n : ℕ, Φ^[n] xs ∈ P0 := by
    intro n
    rw [hΦ_mod n]
    refine Finset.mem_image.mpr ⟨eP ⟨n % q, Nat.mod_lt _ hq_pos⟩, Finset.mem_univ _, ?_⟩
    dsimp [pvert]; rw [eP.symm_apply_apply]
  have hσs_P0 : ∀ x, x ∈ P0 ↔ σs x ∈ P0 := by
    have hone : ∀ x, x ∈ P0 → σs x ∈ P0 := by
      intro x hx
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      -- `σs (Φ^[n] xs) = Φ^[q - n] xs`!
      have hconj : ∀ n : ℕ, n ≤ q → σs (Φ^[n] xs) = Φ^[q - n] xs := by
        intro n hn
        induction n with
        | zero => simp [hxs_fix, hΦ_iter_q]
        | succ n ih =>
          have hprev := ih (by omega)
          -- Apply `Φ` to `σs (Φ^[n+1] xs)`: `Φ (σs (Φ^[n+1] xs)) = τ (σs (σs (τ (σs (Φ^[n] xs))))) = σs (Φ^[n] xs) = Φ^[q-n] xs`!
          have hΦ_inj : Function.Injective Φ := by
            intro a b hab
            have := congrArg (fun z => σs (τ z)) hab
            simpa [Φ, hτ_inv, hσs_inv] using this
          apply hΦ_inj
          have h1 : Φ (σs (Φ^[n + 1] xs)) = σs (Φ^[n] xs) := by
            rw [Function.iterate_succ_apply']
            dsimp [Φ]; rw [hσs_inv, hτ_inv]
          rw [h1, hprev, ← Function.iterate_succ_apply' Φ (q - (n + 1)), show (q - (n + 1)).succ = q - n by omega]
      dsimp [pvert]
      rw [hconj (eP.symm c).val (le_of_lt (eP.symm c).isLt)]
      exact hΦ_mem_P0 _
    intro x
    exact ⟨hone x, fun h => by rw [← hσs_inv x]; exact hone _ h⟩
  have hτ_P0 : ∀ x, x ∈ P0 ↔ τ x ∈ P0 := by
    have hone : ∀ x, x ∈ P0 → τ x ∈ P0 := by
      intro x hx
      have hsx : σs x ∈ P0 := (hσs_P0 x).mp hx
      obtain ⟨c, _, hceq⟩ := Finset.mem_image.mp hsx
      have hτx : τ x = Φ (σs x) := by dsimp [Φ]; rw [hσs_inv]
      rw [hτx, ← hceq]
      dsimp [pvert]
      rw [← Function.iterate_succ_apply' Φ]
      exact hΦ_mem_P0 _
    intro x
    exact ⟨hone x, fun h => by rw [← hτ_inv x]; exact hone _ h⟩
  -- 4. Define `s1` (`τ` on `P0`, `σs` off `P0`) and `s2` (`σs` on `P0`, `τ` off `P0`)!
  let s1 (x : Fin (p * q)) : Fin (p * q) := if x ∈ P0 then τ x else σs x
  let s2 (x : Fin (p * q)) : Fin (p * q) := if x ∈ P0 then σs x else τ x
  have hs1_inv : ∀ x, s1 (s1 x) = x := by
    intro x; dsimp [s1]
    split_ifs with h1 h2 h3
    · exact hτ_inv x
    · exact False.elim (h2 ((hτ_P0 x).mp h1))
    · exact False.elim (h1 ((hσs_P0 x).mpr h3))
    · exact hσs_inv x
  have hs2_inv : ∀ x, s2 (s2 x) = x := by
    intro x; dsimp [s2]
    split_ifs with h1 h2 h3
    · exact hσs_inv x
    · exact False.elim (h2 ((hσs_P0 x).mp h1))
    · exact False.elim (h1 ((hτ_P0 x).mpr h3))
    · exact hτ_inv x
  -- Key identity: `-τ (pvert c) = pvert (c + u) + j * q`!
  have hkey : ∀ c : Fin q, -τ (pvert c) = pvert (c + (u : Fin q)) + ((j * q : ℕ) : Fin (p * q)) := by
    intro c
    have hp0 : pvert c ∈ P0 := Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
    have hy : σs (τ (pvert c)) ∈ P0 := (hσs_P0 _).mp ((hτ_P0 _).mp hp0)
    have hpy : proj (σs (τ (pvert c))) = c + (u : Fin q) := by
      have h1 : σs (τ (pvert c)) = -τ (pvert c) - ((j * q : ℕ) : Fin (p * q)) := rfl
      rw [h1, proj_sub, proj_neg, (hproj_ατ _).2, hpvert_proj, proj_mul_q j]; ring
    have heq : σs (τ (pvert c)) = pvert (c + (u : Fin q)) := by
      rw [← hpy]; exact (hmem_P0_iff _).mp hy
    dsimp [σs] at heq
    linear_combination heq
  -- Coordinates `coord c m = pvert c + m * j * q`:
  let coord (c : Fin q) (m : Fin p) : Fin (p * q) := pvert c + ((m.val * j * q : ℕ) : Fin (p * q))
  have hj_cop : Nat.Coprime j p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj_lo hj_hi)).symm
  have hcoord_surj : ∀ x : Fin (p * q), ∃ c : Fin q, ∃ m : Fin p, coord c m = x := by
    intro x
    have hp_eq : proj (pvert (proj x)) = proj x := hpvert_proj (proj x)
    obtain ⟨d, _, hd⟩ := (proj_eq_iff_exists_mul (pvert (proj x)) x).mp hp_eq
    obtain ⟨w, hw⟩ := exists_mod_inv hj_cop hp.one_lt
    refine ⟨proj x, ⟨(d * w) % p, Nat.mod_lt _ hp_pos⟩, ?_⟩
    conv_rhs => rw [hd]
    dsimp [coord]; congr 1
    apply Fin.ext
    rw [Fin.val_natCast, Fin.val_natCast]
    rw [Nat.mul_mod_mul_right q ((d * w % p) * j) p, Nat.mul_mod_mul_right q d p]
    congr 1
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.mul_mod, mul_assoc, Nat.mul_mod,
      show (w * j) % p = 1 by rw [mul_comm]; exact hw,
      mul_one, Nat.mod_mod_of_dvd _ dvd_rfl]
  have hcoord_mem_P0 : ∀ c m, coord c m ∈ P0 ↔ m.val = 0 := by
    intro c m
    have hproj_c : proj (coord c m) = c := by
      dsimp [coord]; rw [proj_add_natCast, hpvert_proj]
      have : ((m.val * j * q : ℕ) : Fin q) = 0 := by apply Fin.ext; simp
      rw [this, add_zero]
    rw [hmem_P0_iff, hproj_c]
    constructor
    · intro h
      have hz : ((m.val * j * q : ℕ) : Fin (p * q)) = 0 := by dsimp [coord] at h; linear_combination h
      have hv := congrArg Fin.val hz
      simp only [Fin.val_natCast, Fin.val_zero, Nat.mul_mod_mul_right q (m.val * j) p] at hv
      have hpmj : p ∣ m.val * j := Nat.dvd_of_mod_eq_zero (by
        by_contra hne; have : 0 < (m.val * j % p) * q := Nat.mul_pos (by omega) hq_pos; omega)
      rcases hp.dvd_mul.mp hpmj with h1 | h2
      · by_contra hm0; have := Nat.le_of_dvd (by omega) h1; omega
      · exact False.elim (Nat.not_dvd_of_pos_of_lt hj_lo hj_hi h2)
    · intro hm0; dsimp [coord]; rw [hm0]; simp
  have hcoord_add : ∀ c (m : ℕ),
      pvert c + ((m * j * q : ℕ) : Fin (p * q)) = coord c ⟨m % p, Nat.mod_lt _ hp_pos⟩ := by
    intro c m; dsimp [coord]; congr 1
    apply Fin.ext; simp only [Fin.val_natCast]
    rw [Nat.mul_mod_mul_right q (m * j) p, Nat.mul_mod_mul_right q ((m % p) * j) p,
      Nat.mod_mul_mod]
  -- 5. Prove `s1` is a single `(p * q)`-cycle!
  have hs1_ham : ∀ x, ∃ idx : Fin (p * q), (fun y => -s1 y)^[idx.val] 0 = x := by
    let F1 := fun y => -s1 y
    apply ham_of_transitive F1 (neg_comp_inv_bijective s1 hs1_inv).1 (coord 0 0)
    have hF1_zero : ∀ c : Fin q, F1 (coord c 0) = coord (c + (u : Fin q)) ⟨1 % p, Nat.mod_lt _ hp_pos⟩ := by
      intro c
      have hm : coord c 0 ∈ P0 := (hcoord_mem_P0 c 0).mpr rfl
      dsimp [F1, s1]; rw [if_pos hm]
      have h0 : coord c 0 = pvert c := by dsimp [coord]; simp
      rw [h0, hkey c, ← hcoord_add (c + (u : Fin q)) 1]; simp
    have hF1_nz : ∀ c (m : Fin p), m.val ≠ 0 →
        F1 (coord c m) = coord c ⟨(m.val + 1) % p, Nat.mod_lt _ hp_pos⟩ := by
      intro c m hm
      have hnm : coord c m ∉ P0 := fun h => hm ((hcoord_mem_P0 c m).mp h)
      dsimp [F1, s1]; rw [if_neg hnm]
      dsimp [σs]
      rw [← hcoord_add c (m.val + 1)]
      dsimp [coord]; push_cast; ring
    have hF1_steps : ∀ c (n : ℕ), 1 ≤ n → n ≤ p →
        F1^[n] (coord c 0) = coord (c + (u : Fin q)) ⟨n % p, Nat.mod_lt _ hp_pos⟩ := by
      intro c n hn1 hnp
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; simpa using hF1_zero c
        · rw [Function.iterate_succ_apply', ih (by omega) (by omega)]
          have hmod_eq : n % p = n := Nat.mod_eq_of_lt (by omega)
          have hne0 : (⟨n % p, Nat.mod_lt _ hp_pos⟩ : Fin p).val ≠ 0 := by dsimp; omega
          rw [hF1_nz (c + (u : Fin q)) ⟨n % p, Nat.mod_lt _ hp_pos⟩ hne0]
          simp [hmod_eq]
    have hF1_p : ∀ c : Fin q, F1^[p] (coord c 0) = coord (c + (u : Fin q)) 0 := by
      intro c
      have := hF1_steps c p hp.one_le le_rfl
      simpa using this
    have hF1_mp : ∀ a : ℕ, F1^[a * p] (coord 0 0) = coord ((a : Fin q) * (u : Fin q)) 0 := by
      intro a; induction a with
      | zero => simp
      | succ a ih =>
        rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hF1_p]
        congr 1; push_cast; ring
    intro x
    obtain ⟨c, m, rfl⟩ := hcoord_surj x
    obtain ⟨w, hw⟩ := exists_mod_inv hu_cop_q (by omega : 1 < q)
    by_cases hm0 : m.val = 0
    · have hm_eq : m = 0 := Fin.ext (by rw [Fin.val_zero]; exact hm0)
      rw [hm_eq]
      refine ⟨(c.val * w) * p, ?_⟩
      rw [hF1_mp]
      congr 1; apply Fin.ext
      rw [Fin.val_mul, Fin.val_natCast, Fin.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod,
        mul_assoc, Nat.mul_mod, show (w * u) % q = 1 by rw [mul_comm]; exact hw,
        mul_one, Nat.mod_mod_of_dvd _ dvd_rfl, Nat.mod_eq_of_lt c.isLt]
    · let c' : Fin q := c - (u : Fin q)
      refine ⟨m.val + (c'.val * w) * p, ?_⟩
      rw [Function.iterate_add_apply, hF1_mp]
      have hc' : ((c'.val * w : ℕ) : Fin q) * (u : Fin q) = c' := by
        apply Fin.ext
        rw [Fin.val_mul, Fin.val_natCast, Fin.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod,
          mul_assoc, Nat.mul_mod, show (w * u) % q = 1 by rw [mul_comm]; exact hw,
          mul_one, Nat.mod_mod_of_dvd _ dvd_rfl, Nat.mod_eq_of_lt c'.isLt]
      rw [hc', hF1_steps c' m.val (by omega) (le_of_lt m.isLt)]
      have hc_eq : c' + (u : Fin q) = c := by dsimp [c']; ring
      rw [hc_eq]
      congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt m.isLt]
  -- 6. Prove `s2` is a single `(p * q)`-cycle!
  have hs2_ham : ∀ x, ∃ idx : Fin (p * q), (fun y => -s2 y)^[idx.val] 0 = x := by
    let F2 := fun y => -s2 y
    apply ham_of_transitive F2 (neg_comp_inv_bijective s2 hs2_inv).1 (coord 0 0)
    have hF2_zero : ∀ c : Fin q, F2 (coord c 0) = coord c ⟨1 % p, Nat.mod_lt _ hp_pos⟩ := by
      intro c
      have hm : coord c 0 ∈ P0 := (hcoord_mem_P0 c 0).mpr rfl
      dsimp [F2, s2]; rw [if_pos hm]
      dsimp [σs]
      rw [← hcoord_add c 1]
      dsimp [coord]; simp; ring
    have hF2_nz : ∀ c (m : Fin p), m.val ≠ 0 →
        F2 (coord c m) = coord (c + (u : Fin q)) ⟨(m.val + 1) % p, Nat.mod_lt _ hp_pos⟩ := by
      intro c m hm
      have hnm : coord c m ∉ P0 := fun h => hm ((hcoord_mem_P0 c m).mp h)
      dsimp [F2, s2]; rw [if_neg hnm]
      have hproj_c : proj (coord c m) = proj (pvert c) := by
        dsimp [coord]; rw [proj_add_natCast]
        have : ((m.val * j * q : ℕ) : Fin q) = 0 := by apply Fin.ext; simp
        rw [this, add_zero]
      have hτ_shift : -τ (coord c m) = -τ (pvert c) + ((m.val * j * q : ℕ) : Fin (p * q)) := by
        dsimp [τ]; rw [hproj_c]; dsimp [coord]; ring
      rw [hτ_shift, hkey c, ← hcoord_add (c + (u : Fin q)) (m.val + 1)]
      push_cast; ring
    have hF2_steps : ∀ c (n : ℕ), 1 ≤ n → n ≤ p →
        F2^[n] (coord c 0) = coord (c + ((n - 1 : ℕ) : Fin q) * (u : Fin q)) ⟨n % p, Nat.mod_lt _ hp_pos⟩ := by
      intro c n hn1 hnp
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; simpa using hF2_zero c
        · rw [Function.iterate_succ_apply', ih (by omega) (by omega)]
          have hmod_eq : n % p = n := Nat.mod_eq_of_lt (by omega)
          have hne0 : (⟨n % p, Nat.mod_lt _ hp_pos⟩ : Fin p).val ≠ 0 := by dsimp; omega
          rw [hF2_nz _ ⟨n % p, Nat.mod_lt _ hp_pos⟩ hne0]
          congr 1
          · rw [show n + 1 - 1 = (n - 1) + 1 by omega]; push_cast; ring
          · apply Fin.ext; simp [hmod_eq]
    have hF2_p : ∀ c : Fin q, F2^[p] (coord c 0) = coord (c + ((p - 1 : ℕ) : Fin q) * (u : Fin q)) 0 := by
      intro c
      have := hF2_steps c p hp.one_le le_rfl
      simpa using this
    have hF2_ap : ∀ a : ℕ, F2^[a * p] (coord 0 0) = coord ((a : Fin q) * (((p - 1) * u : ℕ) : Fin q)) 0 := by
      intro a; induction a with
      | zero => simp
      | succ a ih =>
        rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hF2_p]
        congr 1; push_cast; ring
    have hcop_step : Nat.Coprime ((p - 1) * u) q := hcop_pm1.mul_left hu_cop_q
    obtain ⟨w, hw⟩ := exists_mod_inv hcop_step (by omega : 1 < q)
    intro x
    obtain ⟨c, m, rfl⟩ := hcoord_surj x
    by_cases hm0 : m.val = 0
    · have hm_eq : m = 0 := Fin.ext (by rw [Fin.val_zero]; exact hm0)
      rw [hm_eq]
      refine ⟨(c.val * w) * p, ?_⟩
      rw [hF2_ap]
      congr 1; apply Fin.ext
      rw [Fin.val_mul, Fin.val_natCast, Fin.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod,
        mul_assoc, Nat.mul_mod, show (w * ((p - 1) * u)) % q = 1 by rw [mul_comm]; exact hw,
        mul_one, Nat.mod_mod_of_dvd _ dvd_rfl, Nat.mod_eq_of_lt c.isLt]
    · let c' : Fin q := c - ((m.val - 1 : ℕ) : Fin q) * (u : Fin q)
      refine ⟨m.val + (c'.val * w) * p, ?_⟩
      rw [Function.iterate_add_apply, hF2_ap]
      have hc' : ((c'.val * w : ℕ) : Fin q) * (((p - 1) * u : ℕ) : Fin q) = c' := by
        apply Fin.ext
        rw [Fin.val_mul, Fin.val_natCast, Fin.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod,
          mul_assoc, Nat.mul_mod, show (w * ((p - 1) * u)) % q = 1 by rw [mul_comm]; exact hw,
          mul_one, Nat.mod_mod_of_dvd _ dvd_rfl, Nat.mod_eq_of_lt c'.isLt]
      rw [hc', hF2_steps c' m.val (by omega) (le_of_lt m.isLt)]
      have hc_eq : c' + ((m.val - 1 : ℕ) : Fin q) * (u : Fin q) = c := by dsimp [c']; ring
      rw [hc_eq]
      congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt m.isLt]
  -- 7. Combine `{α, s1, s2}` into `StepDecomp (p * q) {j*q, u, v}`!
  have hcard3 : ({((j * q : ℕ) : Fin (p * q)), (u : Fin (p * q)), (v : Fin (p * q))} : Finset (Fin (p * q))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne_uv]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_ju, hne_jv⟩
  refine ⟨fun idx =>
    match (Fin.cast hcard3 idx).val with
    | 0 => ⟨α, hα_inv, hα_ham⟩
    | 1 => ⟨s1, hs1_inv, hs1_ham⟩
    | _ => ⟨s2, hs2_inv, hs2_ham⟩, ?_⟩
  intro x
  have hstA : step α x = (stA (proj x) : Fin (p * q)) := by dsimp [step, α]; ring
  have hstT : step τ x = (stT (proj x) : Fin (p * q)) := by dsimp [step, τ]; ring
  have hstS : step σs x = ((j * q : ℕ) : Fin (p * q)) := by dsimp [step, σs]; ring
  have hst1 : step s1 x = if x ∈ P0 then (stT (proj x) : Fin (p * q)) else ((j * q : ℕ) : Fin (p * q)) := by
    dsimp [step, s1]; split_ifs <;> [exact hstT; exact hstS]
  have hst2 : step s2 x = if x ∈ P0 then ((j * q : ℕ) : Fin (p * q)) else (stT (proj x) : Fin (p * q)) := by
    dsimp [step, s2]; split_ifs <;> [exact hstS; exact hstT]
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  have hval_cases : ∀ i : Fin 3, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by intro i; omega
  constructor
  · rintro ⟨idx, rfl⟩
    rcases hval_cases (Fin.cast hcard3 idx) with h0 | h1 | h2
    · simp only [h0, hstA, stA]; split_ifs <;> simp
    · simp only [h1, hst1, stT]; split_ifs <;> simp
    · simp only [h2, hst2, stT]; split_ifs <;> simp
  · rintro (rfl | rfl | rfl)
    · by_cases hxP : x ∈ P0
      · refine ⟨Fin.cast hcard3.symm ⟨2, by omega⟩, ?_⟩; simp [hst2, hxP]
      · refine ⟨Fin.cast hcard3.symm ⟨1, by omega⟩, ?_⟩; simp [hst1, hxP]
    · by_cases hxU : proj x ∈ U
      · refine ⟨Fin.cast hcard3.symm ⟨0, by omega⟩, ?_⟩; simp [hstA, stA, hxU]
      · by_cases hxP : x ∈ P0
        · refine ⟨Fin.cast hcard3.symm ⟨1, by omega⟩, ?_⟩; simp [hst1, stT, hxP, hxU]
        · refine ⟨Fin.cast hcard3.symm ⟨2, by omega⟩, ?_⟩; simp [hst2, stT, hxP, hxU]
    · by_cases hxU : proj x ∈ U
      · by_cases hxP : x ∈ P0
        · refine ⟨Fin.cast hcard3.symm ⟨1, by omega⟩, ?_⟩; simp [hst1, stT, hxP, hxU]
        · refine ⟨Fin.cast hcard3.symm ⟨2, by omega⟩, ?_⟩; simp [hst2, stT, hxP, hxU]
      · refine ⟨Fin.cast hcard3.symm ⟨0, by omega⟩, ?_⟩; simp [hstA, stA, hxU]

/-! ### Elementary matching lemma `match_avoid_one` (10-line induction) -/

private lemma match_avoid_one {α : Type*} [DecidableEq α] :
    ∀ (h : ℕ) (P : Finset α) (bad : α → Fin h → Prop),
      h ≤ P.card →
      (∀ u ∈ P, ∀ j1 j2 : Fin h, bad u j1 → bad u j2 → j1 = j2) →
      (∀ j : Fin h, ∃ u ∈ P, ¬bad u j) →
      ∃ f : Fin h → α, Function.Injective f ∧ ∀ j : Fin h, f j ∈ P ∧ ¬bad (f j) j := by
  intro h
  induction h with
  | zero =>
    intro P bad _ _ _
    exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ h ih =>
    intro P bad hcard huniq hex
    classical
    by_cases hsingle : ∃ j₀ : Fin (h + 1), ∃ u₀ ∈ P, ∀ u ∈ P, u ≠ u₀ → bad u j₀
    · -- Case 1: `j₀` has only one good element `u₀`. Every `u ∈ P.erase u₀` has `bad u j₀`,
      -- so by uniqueness `¬bad u j` for EVERY `j ≠ j₀`!
      obtain ⟨j₀, u₀, hu₀P, hall⟩ := hsingle
      have hu₀_good : ¬bad u₀ j₀ := by
        obtain ⟨v, hvP, hvg⟩ := hex j₀
        by_cases hvu : v = u₀
        · rwa [← hvu]
        · exact False.elim (hvg (hall v hvP hvu))
      have hcard_rem : h ≤ (P.erase u₀).card := by
        rw [Finset.card_erase_of_mem hu₀P]; omega
      -- Embed `Fin h` into `P.erase u₀` via `Finset.equivFin`
      obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq hcard_rem
      let eS : Fin h ≃ S := (Equiv.cast (congrArg Fin hScard.symm)).trans S.equivFin.symm
      -- Map `Fin (h + 1)` by sending `j₀ ↦ u₀` and `j ≠ j₀` via `idxOf`!
      let idxOf (j : Fin (h + 1)) (hjne : j ≠ j₀) : Fin h :=
        if hj : j.val < j₀.val then ⟨j.val, by omega⟩
        else ⟨j.val - 1, by have := Fin.val_ne_of_ne hjne; omega⟩
      have hidx_inj : ∀ (a b : Fin (h + 1)) (ha : a ≠ j₀) (hb : b ≠ j₀),
          idxOf a ha = idxOf b hb → a = b := by
        intro a b ha hb heq
        have hav : a.val ≠ j₀.val := Fin.val_ne_of_ne ha
        have hbv : b.val ≠ j₀.val := Fin.val_ne_of_ne hb
        have hval := congrArg Fin.val heq
        dsimp [idxOf] at hval
        split_ifs at hval <;> (dsimp at hval; apply Fin.ext; omega)
      refine ⟨fun j => if hj : j = j₀ then u₀ else (eS (idxOf j hj)).val, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a = j₀ <;> by_cases hb : b = j₀
        · rw [ha, hb]
        · simp only [dif_pos ha, dif_neg hb] at hab
          have hmem : (eS (idxOf b hb)).val ∈ P.erase u₀ := hSP (eS (idxOf b hb)).property
          exact False.elim ((Finset.mem_erase.mp hmem).1 hab.symm)
        · simp only [dif_neg ha, dif_pos hb] at hab
          have hmem : (eS (idxOf a ha)).val ∈ P.erase u₀ := hSP (eS (idxOf a ha)).property
          exact False.elim ((Finset.mem_erase.mp hmem).1 hab)
        · simp only [dif_neg ha, dif_neg hb] at hab
          have he : eS (idxOf a ha) = eS (idxOf b hb) := Subtype.ext hab
          exact hidx_inj a b ha hb (eS.injective he)
      · intro j
        dsimp
        by_cases hj : j = j₀
        · rw [dif_pos hj, hj]; exact ⟨hu₀P, hu₀_good⟩
        · rw [dif_neg hj]
          have hmem : (eS (idxOf j hj)).val ∈ P.erase u₀ := hSP (eS (idxOf j hj)).property
          have hne : (eS (idxOf j hj)).val ≠ u₀ := (Finset.mem_erase.mp hmem).1
          have hinP : (eS (idxOf j hj)).val ∈ P := Finset.mem_of_mem_erase hmem
          refine ⟨hinP, fun hbad => ?_⟩
          have hbad0 : bad (eS (idxOf j hj)).val j₀ := hall _ hinP hne
          exact hj (huniq _ hinP j j₀ hbad hbad0)
    · -- Case 2: Every `j` has at least two good elements in `P`.
      push_neg at hsingle
      obtain ⟨u₀, hu₀P, hu₀_good⟩ := hex (Fin.last h)
      have hcard' : h ≤ (P.erase u₀).card := by rw [Finset.card_erase_of_mem hu₀P]; omega
      have huniq' : ∀ u ∈ P.erase u₀, ∀ j1 j2 : Fin h, bad u j1.castSucc → bad u j2.castSucc → j1 = j2 := by
        intro u hu j1 j2 h1 h2
        exact Fin.castSucc_injective h (huniq u (Finset.mem_of_mem_erase hu) _ _ h1 h2)
      have hex' : ∀ j : Fin h, ∃ u ∈ P.erase u₀, ¬bad u j.castSucc := by
        intro j
        obtain ⟨v, hvP, hvn, hvg⟩ := hsingle j.castSucc u₀ hu₀P
        exact ⟨v, Finset.mem_erase.mpr ⟨hvn, hvP⟩, hvg⟩
      obtain ⟨f', hf'_inj, hf'_spec⟩ := ih (P.erase u₀) (fun u j => bad u j.castSucc) hcard' huniq' hex'
      refine ⟨Fin.snoc f' u₀, ?_, ?_⟩
      · intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
        · rfl
        · rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact False.elim ((Finset.mem_erase.mp (hf'_spec b').1).1 hab.symm)
        · rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact False.elim ((Finset.mem_erase.mp (hf'_spec a').1).1 hab)
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hf'_inj hab)
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simpa using ⟨hu₀P, hu₀_good⟩
        · simpa using ⟨Finset.mem_of_mem_erase (hf'_spec j').1, (hf'_spec j').2⟩

/-! ### Main inductive theorem: `StepDecomp k S_k` for all `k ≥ 11`, `gcd(k, 210) = 1` -/

private def S_set (k : ℕ) [NeZero k] : Finset (Fin k) :=
  (Finset.Icc 4 ((k - 1) / 2)).image (fun s : ℕ => (s : Fin k))

private lemma S_set_card {k : ℕ} [NeZero k] (hk : 11 ≤ k) (hodd : k % 2 = 1) :
    (S_set k).card = (k - 7) / 2 := by
  dsimp [S_set]
  rw [Finset.card_image_of_injOn]
  · rw [Nat.card_Icc]; omega
  · intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hv := congrArg Fin.val heq
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : a < k),
      Nat.mod_eq_of_lt (by omega : b < k)] at hv
    exact hv

set_option maxHeartbeats 1200000 in
private lemma stepDecomp_S_set : ∀ (k : ℕ) [NeZero k],
    11 ≤ k → ¬(2 ∣ k) → ¬(3 ∣ k) → ¬(5 ∣ k) → ¬(7 ∣ k) →
    StepDecomp k (S_set k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro _ hk h2 h3 h5 h7
    have hodd : k % 2 = 1 := by omega
    by_cases hprime : Nat.Prime k
    · -- Base case: `k` is prime -> every `s ∈ S_set k` is a unit!
      have hdecomp_finset : ∀ T : Finset (Fin k), (∀ s ∈ T, Nat.Coprime s.val k) → StepDecomp k T := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; exact StepDecomp.empty k
        | insert a s ha ihT =>
          intro hcop
          rw [← Finset.union_singleton, Finset.union_comm]
          exact StepDecomp.union (Finset.disjoint_singleton_left.mpr ha)
            (StepDecomp.singleton a (hcop a (Finset.mem_insert_self a s)))
            (ihT fun b hb => hcop b (Finset.mem_insert_of_mem hb))
      apply hdecomp_finset
      intro s hs
      simp only [S_set, Finset.mem_image, Finset.mem_Icc] at hs
      obtain ⟨n, ⟨hn1, hn2⟩, rfl⟩ := hs
      have hlt : n < k := by omega
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt hlt]
      exact (hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hlt)).symm
    · -- Composite case: `k = p * q` where `p = k.minFac ≥ 11`, `q = k / p ≥ p ≥ 11`.
      let p := k.minFac
      let q := k / p
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ k := Nat.minFac_dvd k
      have hk_eq : k = p * q := (Nat.mul_div_cancel' hp_dvd).symm
      have hp_ge11 : 11 ≤ p := by
        by_contra hlt; push_neg at hlt
        have hp2 : 2 ≤ p := hp.two_le
        interval_cases p
        · exact h2 hp_dvd
        · exact h3 hp_dvd
        · exact (by decide : ¬Nat.Prime 4) hp
        · exact h5 hp_dvd
        · exact (by decide : ¬Nat.Prime 6) hp
        · exact h7 hp_dvd
        · exact (by decide : ¬Nat.Prime 8) hp
        · exact (by decide : ¬Nat.Prime 9) hp
        · exact (by decide : ¬Nat.Prime 10) hp
      have hp_odd : p % 2 = 1 := by
        have := hp.eq_two_or_odd; omega
      have hq_ge_p : p ≤ q := by
        have hsq : p ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hprime
        nlinarith
      have hq_ge11 : 11 ≤ q := le_trans hp_ge11 hq_ge_p
      have hq_lt_k : q < k := by nlinarith
      have hq_dvd : q ∣ k := ⟨p, by rw [hk_eq, mul_comm]⟩
      have hq2 : ¬(2 ∣ q) := fun hd => h2 (dvd_trans hd hq_dvd)
      have hq3 : ¬(3 ∣ q) := fun hd => h3 (dvd_trans hd hq_dvd)
      have hq5 : ¬(5 ∣ q) := fun hd => h5 (dvd_trans hd hq_dvd)
      have hq7 : ¬(7 ∣ q) := fun hd => h7 (dvd_trans hd hq_dvd)
      have hq_odd : q % 2 = 1 := by omega
      have hcop_pm1 : Nat.Coprime (p - 1) q := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let g := Nat.gcd (p - 1) q
        have hg_gt1 : 1 < g := by
          have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q (by omega)
          omega
        let ell := g.minFac
        have hell_p : Nat.Prime ell := Nat.minFac_prime (by omega)
        have hell_dvd_pm1 : ell ∣ p - 1 := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
        have hell_dvd_q : ell ∣ q := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
        have hell_dvd_k : ell ∣ k := dvd_trans hell_dvd_q hq_dvd
        have hell_ge_p : p ≤ ell := Nat.minFac_le_of_dvd hell_p.two_le hell_dvd_k
        have hell_le_pm1 : ell ≤ p - 1 := Nat.le_of_dvd (by omega) hell_dvd_pm1
        omega
      -- Transport across `k = p * q` via `have hgoal : StepDecomp (p * q) (S_set (p * q))`!
      letI : NeZero q := ⟨by omega⟩
      letI : NeZero (p * q) := ⟨by omega⟩
      have hSq : StepDecomp q (S_set q) := ih q hq_lt_k hq_ge11 hq2 hq3 hq5 hq7
      suffices hmain : StepDecomp (p * q) (S_set (p * q)) by
        have hcast : ∀ {n m : ℕ} [NeZero n] [NeZero m], n = m → StepDecomp m (S_set m) → StepDecomp n (S_set n) := by
          intro n m _ _ hnm; subst hnm; exact id
        exact hcast hk_eq hmain
      let h := (p - 1) / 2
      have hh5 : 5 ≤ h := by omega
      have hp_eq_2h1 : p = 2 * h + 1 := by omega
      -- Part A1: positive lifts of `S_set q` (`L = h + 1`)
      have hA1 := StepDecomp.lift hp hq_odd (by omega) (by omega : 2 ≤ h + 1) (by omega : h + 1 < p) hSq
      -- Part A2: negative lifts of `S_set q` (`L = h`)
      have hA2 := StepDecomp.lift hp hq_odd (by omega) (by omega : 2 ≤ h) (by omega : h < p) (StepDecomp.neg hSq)
      -- Helper: `StepDecomp` over pairwise disjoint `biUnion` and over a Finset of units
      have hdecomp_biUnion : ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (F : ι → Finset (Fin (p * q))),
          Set.PairwiseDisjoint (I : Set ι) F → (∀ i ∈ I, StepDecomp (p * q) (F i)) →
          StepDecomp (p * q) (I.biUnion F) := by
        intro ι _ I F
        induction I using Finset.induction_on with
        | empty => intros; simpa using StepDecomp.empty (p * q)
        | insert a s ha ihI =>
          intro hpd hdec
          rw [Finset.biUnion_insert]
          have hdisj : Disjoint (F a) (s.biUnion F) := by
            rw [Finset.disjoint_biUnion_right]
            intro b hb
            exact hpd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
          exact StepDecomp.union hdisj (hdec a (Finset.mem_insert_self a s))
            (ihI (hpd.subset (Finset.subset_insert a s)) (fun b hb => hdec b (Finset.mem_insert_of_mem hb)))
      have hdecomp_units : ∀ T : Finset (Fin (p * q)),
          (∀ s ∈ T, Nat.Coprime s.val (p * q)) → StepDecomp (p * q) T := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; exact StepDecomp.empty (p * q)
        | insert a s ha ihT =>
          intro hcop
          rw [← Finset.union_singleton, Finset.union_comm]
          exact StepDecomp.union (Finset.disjoint_singleton_left.mpr ha)
            (StepDecomp.singleton a (hcop a (Finset.mem_insert_self a s)))
            (ihT fun b hb => hcop b (Finset.mem_insert_of_mem hb))
      -- Part B: 6 columns `(r, pos)` for `r ∈ {1, 2, 3}`, `pos ∈ {true, false}`, `a ∈ {1, ..., h}`!
      let colR (c : Fin 6) : ℕ := c.val / 2 + 1
      let colPos (c : Fin 6) : Bool := c.val % 2 == 0
      let colVal (c : Fin 6) (a : ℕ) : ℕ := if colPos c then a * q + colR c else a * q - colR c
      have hcolR_bounds : ∀ c : Fin 6, 1 ≤ colR c ∧ colR c ≤ 3 := by intro c; dsimp [colR]; omega
      have hcolVal_bounds : ∀ c : Fin 6, ∀ a, 1 ≤ a → a ≤ h → 4 ≤ colVal c a ∧ colVal c a ≤ (p * q - 1) / 2 := by
        intro c a ha1 hah
        have ⟨hr1, hr3⟩ := hcolR_bounds c
        dsimp [colVal]
        split_ifs
        · constructor
          · nlinarith
          · have : a * q + colR c ≤ h * q + 3 := by nlinarith
            have : h * q + 3 ≤ (p * q - 1) / 2 := by
              have : 2 * (h * q + 3) + 1 ≤ p * q := by nlinarith
              omega
            omega
        · constructor
          · have : 1 * q - 3 ≤ a * q - colR c := by
              have : 1 * q ≤ a * q := by nlinarith
              omega
            omega
          · have : a * q - colR c ≤ h * q := Nat.sub_le_of_le_add (by nlinarith)
            have : 2 * (h * q) + 1 ≤ p * q := by nlinarith
            omega
      have hcolVal_lt : ∀ c : Fin 6, ∀ a, 1 ≤ a → a ≤ h → colVal c a < p * q := by
        intro c a ha1 hah
        have := (hcolVal_bounds c a ha1 hah).2
        omega
      have hcolR_cop_q : ∀ c : Fin 6, Nat.Coprime (colR c) q := by
        intro c
        have ⟨hr1, hr3⟩ := hcolR_bounds c
        interval_cases hcr : colR c
        · exact Nat.coprime_one_left q
        · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hq2
        · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hq3
      have hcolVal_cop_q : ∀ c : Fin 6, ∀ a, 1 ≤ a → Nat.Coprime (colVal c a) q := by
        intro c a ha1
        have ⟨hr1, hr3⟩ := hcolR_bounds c
        have hcr := hcolR_cop_q c
        dsimp [colVal]
        split_ifs
        · rw [add_comm]; simpa [Nat.coprime_add_mul_right_left] using hcr
        · have heq : a * q - colR c = (a - 1) * q + (q - colR c) := by
            have hle1 : colR c ≤ a * q := by nlinarith
            zify [ha1, show colR c ≤ q by omega, hle1]; ring
          rw [heq, add_comm, Nat.coprime_add_mul_right_left]
          exact coprime_sub_self_q (by omega) hcr
      -- Injectivity of `(c, a) ↦ (colVal c a : Fin (p * q))` on `Fin 6 × Icc 1 h`!
      have hcolVal_inj : ∀ c1 c2 : Fin 6, ∀ a1 a2 : ℕ,
          1 ≤ a1 → a1 ≤ h → 1 ≤ a2 → a2 ≤ h →
          (colVal c1 a1 : Fin (p * q)) = (colVal c2 a2 : Fin (p * q)) → c1 = c2 ∧ a1 = a2 := by
        intro c1 c2 a1 a2 ha1 ha1h ha2 ha2h heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt (hcolVal_lt c1 a1 ha1 ha1h),
          Nat.mod_eq_of_lt (hcolVal_lt c2 a2 ha2 ha2h)] at hv
        have ⟨hr1_lo, hr1_hi⟩ := hcolR_bounds c1
        have ⟨hr2_lo, hr2_hi⟩ := hcolR_bounds c2
        have hmod := congrArg (· % q) hv
        dsimp [colVal] at hv hmod
        -- Compare `(colVal c a) % q`: `colR c` (in `{1,2,3}`) if `colPos c`, else `q - colR c` (in `{q-3,q-2,q-1}`).
        have hmod_val : ∀ c : Fin 6, ∀ a, 1 ≤ a →
            (if colPos c then a * q + colR c else a * q - colR c) % q =
            if colPos c then colR c else q - colR c := by
          intro c a ha
          have ⟨hlo, hhi⟩ := hcolR_bounds c
          split_ifs
          · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          · have he : a * q - colR c = (a - 1) * q + (q - colR c) := by
              have hle1 : colR c ≤ a * q := by nlinarith
              zify [ha, show colR c ≤ q by omega, hle1]; ring
            rw [he, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_val c1 a1 ha1, hmod_val c2 a2 ha2] at hmod
        have hc_eq : c1 = c2 := by
          apply Fin.ext
          dsimp [colR, colPos] at hmod ⊢
          split_ifs at hmod with hp1 hp2 hp2
          · simp only [beq_iff_eq] at hp1 hp2; omega
          · omega
          · omega
          · simp only [beq_iff_eq] at hp1 hp2; omega
        subst hc_eq
        refine ⟨rfl, ?_⟩
        by_cases hp1 : colPos c1 = true
        · rw [if_pos hp1, if_pos hp1] at hv
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (by omega)
        · rw [if_neg hp1, if_neg hp1] at hv
          have h1 : colR c1 ≤ a1 * q := le_trans (by omega : colR c1 ≤ 1 * q) (Nat.mul_le_mul_right q ha1)
          have h2 : colR c1 ≤ a2 * q := le_trans (by omega : colR c1 ≤ 1 * q) (Nat.mul_le_mul_right q ha2)
          have hm : a1 * q = a2 * q := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) hm
      -- For each column `c : Fin 6`, at most one `a ∈ Icc 1 h` has `p ∣ colVal c a`!
      have hbad_uniq_col : ∀ c : Fin 6, ∀ a1 a2, 1 ≤ a1 → a1 ≤ h → 1 ≤ a2 → a2 ≤ h →
          p ∣ colVal c a1 → p ∣ colVal c a2 → a1 = a2 := by
        intro c a1 a2 ha1 ha1h ha2 ha2h hd1 hd2
        have ⟨hr1, hr3⟩ := hcolR_bounds c
        have hnpq : ¬(p ∣ q) := by
          intro hpq
          dsimp [colVal] at hd1
          by_cases hpos : colPos c = true
          · rw [if_pos hpos] at hd1
            have : p ∣ colR c := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpq a1)).mp hd1
            have := Nat.le_of_dvd (by omega) this; omega
          · rw [if_neg hpos] at hd1
            have hle1 : colR c ≤ a1 * q := le_trans (by omega : colR c ≤ 1 * q) (Nat.mul_le_mul_right q ha1)
            have he : (a1 * q - colR c) + colR c = a1 * q := Nat.sub_add_cancel hle1
            have hd_sum : p ∣ (a1 * q - colR c) + colR c := by rw [he]; exact dvd_mul_of_dvd_right hpq a1
            have : p ∣ colR c := (Nat.dvd_add_right hd1).mp hd_sum
            have := Nat.le_of_dvd (by omega) this; omega
        by_contra hne
        have hdiff_dvd : p ∣ (if a1 < a2 then a2 - a1 else a1 - a2) * q := by
          dsimp [colVal] at hd1 hd2
          by_cases hpos : colPos c = true
          · rw [if_pos hpos] at hd1 hd2
            split_ifs with hlt
            · have : (a1 * q + colR c) + (a2 - a1) * q = a2 * q + colR c := by zify [le_of_lt hlt]; ring
              exact (Nat.dvd_add_right hd1).mp (this ▸ hd2)
            · have : (a2 * q + colR c) + (a1 - a2) * q = a1 * q + colR c := by zify [show a2 ≤ a1 by omega]; ring
              exact (Nat.dvd_add_right hd2).mp (this ▸ hd1)
          · rw [if_neg hpos] at hd1 hd2
            have h1 : colR c ≤ a1 * q := le_trans (by omega : colR c ≤ 1 * q) (Nat.mul_le_mul_right q ha1)
            have h2 : colR c ≤ a2 * q := le_trans (by omega : colR c ≤ 1 * q) (Nat.mul_le_mul_right q ha2)
            split_ifs with hlt
            · have : (a1 * q - colR c) + (a2 - a1) * q = a2 * q - colR c := by
                zify [le_of_lt hlt, h1, h2]; ring
              exact (Nat.dvd_add_right hd1).mp (this ▸ hd2)
            · have : (a2 * q - colR c) + (a1 - a2) * q = a1 * q - colR c := by
                zify [show a2 ≤ a1 by omega, h1, h2]; ring
              exact (Nat.dvd_add_right hd2).mp (this ▸ hd1)
        rcases hp.dvd_mul.mp hdiff_dvd with h1 | h2
        · have hpos : 0 < (if a1 < a2 then a2 - a1 else a1 - a2) := by split_ifs <;> omega
          have hle := Nat.le_of_dvd hpos h1
          split_ifs at hle <;> omega
        · exact hnpq h2
      -- For each `r ∈ {0, 1, 2}`, AT MOST ONE of column `2*r` (+r) and `2*r+1` (-r) has a `p`-divisible element!
      have hbad_opposite : ∀ (rIdx : Fin 3) (a1 a2 : ℕ),
          1 ≤ a1 → a1 ≤ h → 1 ≤ a2 → a2 ≤ h →
          p ∣ colVal ⟨2 * rIdx.val, by omega⟩ a1 →
          p ∣ colVal ⟨2 * rIdx.val + 1, by omega⟩ a2 → False := by
        intro rIdx a1 a2 ha1 ha1h ha2 ha2h hd1 hd2
        have hp1 : colPos ⟨2 * rIdx.val, by omega⟩ = true := by dsimp [colPos]; simp
        have hp2 : colPos ⟨2 * rIdx.val + 1, by omega⟩ = false := by dsimp [colPos]; simp
        have hr_eq : colR ⟨2 * rIdx.val, by omega⟩ = colR ⟨2 * rIdx.val + 1, by omega⟩ := by
          dsimp [colR]; omega
        have hr_lo : 1 ≤ colR ⟨2 * rIdx.val, by omega⟩ := (hcolR_bounds _).1
        have hr_hi : colR ⟨2 * rIdx.val, by omega⟩ ≤ 3 := (hcolR_bounds _).2
        dsimp [colVal] at hd1 hd2
        rw [hp1, if_pos rfl] at hd1
        rw [hp2, if_neg Bool.false_ne_true, ← hr_eq] at hd2
        have hsum : (a1 * q + colR ⟨2 * rIdx.val, by omega⟩) + (a2 * q - colR ⟨2 * rIdx.val, by omega⟩) = (a1 + a2) * q := by
          have : colR ⟨2 * rIdx.val, by omega⟩ ≤ a2 * q :=
            le_trans (by omega : colR ⟨2 * rIdx.val, by omega⟩ ≤ 1 * q) (Nat.mul_le_mul_right q ha2)
          zify [this]; ring
        have hsum_dvd : p ∣ (a1 + a2) * q := hsum ▸ dvd_add hd1 hd2
        rcases hp.dvd_mul.mp hsum_dvd with h1 | h2
        · have := Nat.le_of_dvd (by omega) h1; omega
        · have : p ∣ colR ⟨2 * rIdx.val, by omega⟩ := (Nat.dvd_add_right (dvd_mul_of_dvd_right h2 a1)).mp hd1
          have := Nat.le_of_dvd (by omega) this; omega
      -- Step B0: For each column `c : Fin 6`, split `Finset.Icc 1 h` into `badPair c` (card 0 or 2, decomposed via `pair_2step`)
      -- and `remCol c` (card `h` or `h - 2`, all coprime to `p`).
      let hasBad (c : Fin 6) : Prop := ∃ a ∈ Finset.Icc 1 h, p ∣ colVal c a
      letI : DecidablePred hasBad := Classical.decPred hasBad
      let badPairIdx (c : Fin 6) : Finset ℕ :=
        if hb : hasBad c then
          let a := Classical.choose hb
          let b := if a = 1 then 2 else 1
          {a, b}
        else ∅
      let remCol (c : Fin 6) : Finset ℕ := Finset.Icc 1 h \ badPairIdx c
      have hbadPair_sub : ∀ c : Fin 6, badPairIdx c ⊆ Finset.Icc 1 h := by
        intro c x hx
        dsimp [badPairIdx] at hx
        by_cases hb : hasBad c
        · rw [dif_pos hb] at hx
          have ha := (Classical.choose_spec hb).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ha
          · simp only [Finset.mem_Icc]; split_ifs <;> omega
        · rw [dif_neg hb] at hx
          exact False.elim (Finset.notMem_empty x hx)
      have hbadPair_card : ∀ c : Fin 6, (badPairIdx c).card = if hasBad c then 2 else 0 := by
        intro c; dsimp [badPairIdx]
        by_cases hb : hasBad c
        · rw [dif_pos hb, if_pos hb]
          apply Finset.card_pair; split_ifs <;> omega
        · rw [dif_neg hb, if_neg hb]; simp
      have hremCol_card : ∀ c : Fin 6, (remCol c).card = if hasBad c then h - 2 else h := by
        intro c
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hbadPair_sub c), Nat.card_Icc, hbadPair_card c]
        split_ifs <;> omega
      have hremCol_ndvd_p : ∀ c : Fin 6, ∀ a ∈ remCol c, ¬(p ∣ colVal c a) := by
        intro c a ha hdvd
        have haI : a ∈ Finset.Icc 1 h := (Finset.mem_sdiff.mp ha).1
        have haN : a ∉ badPairIdx c := (Finset.mem_sdiff.mp ha).2
        have hb : hasBad c := ⟨a, haI, hdvd⟩
        have ha0 := Classical.choose_spec hb
        have heq : a = Classical.choose hb := by
          have haI' := Finset.mem_Icc.mp haI
          have ha0' := Finset.mem_Icc.mp ha0.1
          exact hbad_uniq_col c a (Classical.choose hb) haI'.1 haI'.2 ha0'.1 ha0'.2 hdvd ha0.2
        apply haN
        dsimp [badPairIdx]; rw [dif_pos hb, heq]; simp
      have hdecomp_badPair : ∀ c : Fin 6, StepDecomp (p * q) ((badPairIdx c).image (fun a => (colVal c a : Fin (p * q)))) := by
        intro c
        dsimp [badPairIdx]
        by_cases hb : hasBad c
        · rw [dif_pos hb]
          let a := Classical.choose hb
          let b := if a = 1 then 2 else 1
          have haI := Finset.mem_Icc.mp (Classical.choose_spec hb).1
          have hbI : 1 ≤ b ∧ b ≤ h := by dsimp [b]; split_ifs <;> omega
          have hab_ne : a ≠ b := by dsimp [b]; split_ifs <;> omega
          have hdiff : (if colVal c a ≤ colVal c b then colVal c b - colVal c a else colVal c a - colVal c b) =
              (if a ≤ b then b - a else a - b) * q := by
            have ⟨hr1, hr3⟩ := hcolR_bounds c
            have h1 : colR c ≤ a * q := le_trans (by omega : colR c ≤ 1 * q) (Nat.mul_le_mul_right q haI.1)
            have h2 : colR c ≤ b * q := le_trans (by omega : colR c ≤ 1 * q) (Nat.mul_le_mul_right q hbI.1)
            dsimp [colVal]
            by_cases hpos : colPos c = true
            · simp only [hpos, ↓reduceIte]
              by_cases hab : a ≤ b
              · have hle : a * q + colR c ≤ b * q + colR c := Nat.add_le_add_right (Nat.mul_le_mul_right q hab) _
                rw [if_pos hle, if_pos hab]; zify [hab, hle]; ring
              · have hlt : b < a := by omega
                have hgt : b * q + colR c < a * q + colR c := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hlt (by omega)) _
                rw [if_neg (not_le.mpr hgt), if_neg hab]; zify [le_of_lt hlt, le_of_lt hgt]; ring
            · simp only [hpos, Bool.false_eq_true, ↓reduceIte]
              by_cases hab : a ≤ b
              · have hle : a * q - colR c ≤ b * q - colR c := Nat.sub_le_sub_right (Nat.mul_le_mul_right q hab) _
                rw [if_pos hle, if_pos hab]; zify [hab, hle, h1, h2]; ring
              · have hlt : b < a := by omega
                have hgt : b * q - colR c < a * q - colR c := by
                  have : b * q < a * q := Nat.mul_lt_mul_of_pos_right hlt (by omega)
                  omega
                rw [if_neg (not_le.mpr hgt), if_neg hab]; zify [le_of_lt hlt, le_of_lt hgt, h1, h2]; ring
          rw [Finset.image_insert, Finset.image_singleton]
          apply StepDecomp.pair_2step hp (by omega) hq_odd (by omega) (colVal c a) (colVal c b)
            (hcolVal_lt c a haI.1 haI.2) (hcolVal_lt c b hbI.1 hbI.2)
            (hcolVal_cop_q c a haI.1)
          · rw [hdiff]; exact dvd_mul_left q _
          · rw [hdiff, Nat.mul_div_cancel _ (by omega)]
            intro hd
            have hpos : 0 < (if a ≤ b then b - a else a - b) := by split_ifs <;> omega
            have hle := Nat.le_of_dvd hpos hd
            split_ifs at hle <;> omega
        · rw [dif_neg hb]; simpa using StepDecomp.empty (p * q)
      -- Step B1: Pair consecutive sorted elements of `remCol c`!
      let remList (c : Fin 6) : List ℕ := (remCol c).sort (· ≤ ·)
      have hremList_len : ∀ c : Fin 6, (remList c).length = (remCol c).card := fun c => Finset.length_sort _
      have hremList_lt : ∀ c : Fin 6, ∀ i j : ℕ, (hi : i < (remList c).length) → (hj : j < (remList c).length) →
          i < j → (remList c)[i] < (remList c)[j] := by
        intro c i j hi hj hij
        have hle : (remList c)[i] ≤ (remList c)[j] :=
          List.pairwise_iff_getElem.mp ((remCol c).pairwise_sort (· ≤ ·)) i j hi hj hij
        have hne : (remList c)[i] ≠ (remList c)[j] :=
          List.pairwise_iff_getElem.mp ((remCol c).sort_nodup (· ≤ ·)) i j hi hj hij
        exact lt_of_le_of_ne hle hne
      have hremList_mem : ∀ c : Fin 6, ∀ x, x ∈ remList c ↔ x ∈ remCol c := fun c x => Finset.mem_sort _
      -- Build the Finset of pairs `P : Finset (Fin 6 × ℕ)` where `(c, idx)` represents pair `(remList c [2*idx], remList c [2*idx + 1])`!
      let numPairs (c : Fin 6) : ℕ := (remCol c).card / 2
      let P : Finset (Fin 6 × ℕ) :=
        Finset.univ.biUnion (fun c : Fin 6 => (Finset.range (numPairs c)).image (fun idx => (c, idx)))
      let pairA (u : Fin 6 × ℕ) : ℕ := (remList u.1).getD (2 * u.2) 0
      let pairB (u : Fin 6 × ℕ) : ℕ := (remList u.1).getD (2 * u.2 + 1) 0
      have hpair_props : ∀ u ∈ P, 2 * u.2 + 1 < (remList u.1).length ∧
          pairA u ∈ remCol u.1 ∧ pairB u ∈ remCol u.1 ∧ pairA u < pairB u := by
        intro u hu
        simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range] at hu
        obtain ⟨c, idx, hidx, rfl⟩ := hu
        have hlen : 2 * idx + 1 < (remList c).length := by
          rw [hremList_len]; dsimp [numPairs] at hidx; omega
        have hlen0 : 2 * idx < (remList c).length := by omega
        have hA : pairA (c, idx) = (remList c)[2 * idx] := List.getD_eq_getElem _ _ hlen0
        have hB : pairB (c, idx) = (remList c)[2 * idx + 1] := List.getD_eq_getElem _ _ hlen
        refine ⟨hlen, ?_, ?_, ?_⟩
        · rw [hA, ← hremList_mem]; exact List.getElem_mem hlen0
        · rw [hB, ← hremList_mem]; exact List.getElem_mem hlen
        · rw [hA, hB]; exact hremList_lt c (2 * idx) (2 * idx + 1) hlen0 hlen (by omega)
      -- Cardinality of `P`: `P.card ≥ 6 * (h / 2) - 3 ≥ max h 9`!
      have hP_card_eq : P.card = ∑ c : Fin 6, numPairs c := by
        dsimp [P]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2), Finset.card_range]
        · intro c1 _ c2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_image] at hx1 hx2
          obtain ⟨i1, _, rfl⟩ := hx1
          obtain ⟨i2, _, h2⟩ := hx2
          exact hne (Prod.mk.inj h2).1.symm
      have hP_card_ge : 6 * (h / 2) - 3 ≤ P.card := by
        rw [hP_card_eq]
        have hpair_sum : ∀ rIdx : Fin 3,
            2 * (h / 2) - 1 ≤ numPairs ⟨2 * rIdx.val, by omega⟩ + numPairs ⟨2 * rIdx.val + 1, by omega⟩ := by
          intro rIdx
          dsimp [numPairs]
          rw [hremCol_card, hremCol_card]
          by_cases hb1 : hasBad ⟨2 * rIdx.val, by omega⟩ <;> by_cases hb2 : hasBad ⟨2 * rIdx.val + 1, by omega⟩
          · exfalso
            obtain ⟨a1, ha1, hd1⟩ := hb1
            obtain ⟨a2, ha2, hd2⟩ := hb2
            exact hbad_opposite rIdx a1 a2 (Finset.mem_Icc.mp ha1).1 (Finset.mem_Icc.mp ha1).2
              (Finset.mem_Icc.mp ha2).1 (Finset.mem_Icc.mp ha2).2 hd1 hd2
          · simp only [if_pos hb1, if_neg hb2]; omega
          · simp only [if_neg hb1, if_pos hb2]; omega
          · simp only [if_neg hb1, if_neg hb2]; omega
        have h6 : ∑ c : Fin 6, numPairs c =
            (numPairs ⟨0, by omega⟩ + numPairs ⟨1, by omega⟩) +
            (numPairs ⟨2, by omega⟩ + numPairs ⟨3, by omega⟩) +
            (numPairs ⟨4, by omega⟩ + numPairs ⟨5, by omega⟩) := by
          simp [Fin.sum_univ_six]; ring
        have s0 : 2 * (h / 2) - 1 ≤ numPairs ⟨0, by omega⟩ + numPairs ⟨1, by omega⟩ := hpair_sum ⟨0, by omega⟩
        have s1 : 2 * (h / 2) - 1 ≤ numPairs ⟨2, by omega⟩ + numPairs ⟨3, by omega⟩ := hpair_sum ⟨1, by omega⟩
        have s2 : 2 * (h / 2) - 1 ≤ numPairs ⟨4, by omega⟩ + numPairs ⟨5, by omega⟩ := hpair_sum ⟨2, by omega⟩
        omega
      have hP_ge_9 : 9 ≤ P.card := by omega
      have hP_ge_h : h ≤ P.card := by omega
      -- Define `bad : Fin 6 × ℕ → Fin h → Prop` for `match_avoid_one`!
      let bad (u : Fin 6 × ℕ) (j : Fin h) : Prop :=
        (p : ℤ) ∣ (if colPos u.1 then (q : ℤ) * ((pairA u : ℤ) + pairB u - (j.val + 1)) + 2 * (colR u.1 : ℤ)
                   else (q : ℤ) * ((pairA u : ℤ) + pairB u - (j.val + 1)) - 2 * (colR u.1 : ℤ))
      have hbad_uniq : ∀ u ∈ P, ∀ j1 j2 : Fin h, bad u j1 → bad u j2 → j1 = j2 := by
        intro u _ j1 j2 h1 h2
        have ⟨hr1, hr3⟩ := hcolR_bounds u.1
        by_cases hpq : p ∣ q
        · exfalso
          have hpqZ : (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast hpq
          dsimp [bad] at h1
          split_ifs at h1
          · have h2r : (p : ℤ) ∣ 2 * (colR u.1 : ℤ) := (dvd_add_right (dvd_mul_of_dvd_left hpqZ _)).mp h1
            have h2rn : p ∣ 2 * colR u.1 := Int.ofNat_dvd.mp (by exact_mod_cast h2r)
            have := Nat.le_of_dvd (by omega) h2rn; omega
          · have h2r : (p : ℤ) ∣ 2 * (colR u.1 : ℤ) := (dvd_sub_right (dvd_mul_of_dvd_left hpqZ _)).mp h1
            have h2rn : p ∣ 2 * colR u.1 := Int.ofNat_dvd.mp (by exact_mod_cast h2r)
            have := Nat.le_of_dvd (by omega) h2rn; omega
        · have hsub : (p : ℤ) ∣ (q : ℤ) * ((j2.val : ℤ) - j1.val) := by
            have hid : (q : ℤ) * ((j2.val : ℤ) - j1.val) =
                (if colPos u.1 then (q : ℤ) * ((pairA u : ℤ) + pairB u - (j1.val + 1)) + 2 * (colR u.1 : ℤ)
                 else (q : ℤ) * ((pairA u : ℤ) + pairB u - (j1.val + 1)) - 2 * (colR u.1 : ℤ)) -
                (if colPos u.1 then (q : ℤ) * ((pairA u : ℤ) + pairB u - (j2.val + 1)) + 2 * (colR u.1 : ℤ)
                 else (q : ℤ) * ((pairA u : ℤ) + pairB u - (j2.val + 1)) - 2 * (colR u.1 : ℤ)) := by
              split_ifs <;> ring
            rw [hid]; exact dvd_sub h1 h2
          have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          rcases hp_int.dvd_or_dvd hsub with hq_dvd_p | hj_dvd_p
          · exact False.elim (hpq (Int.ofNat_dvd.mp hq_dvd_p))
          · by_contra hne
            have hne_v : j1.val ≠ j2.val := Fin.val_ne_of_ne hne
            rcases lt_or_gt_of_ne hne_v with hlt | hgt
            · have hnat : p ∣ (j2.val - j1.val) := Int.ofNat_dvd.mp (by
                have : ((j2.val - j1.val : ℕ) : ℤ) = (j2.val : ℤ) - j1.val := by zify [le_of_lt hlt]
                rwa [this])
              have := Nat.le_of_dvd (by omega) hnat; omega
            · have hnat : p ∣ (j1.val - j2.val) := Int.ofNat_dvd.mp (by
                have : ((j1.val - j2.val : ℕ) : ℤ) = -((j2.val : ℤ) - j1.val) := by zify [le_of_lt hgt]; ring
                rw [this]; exact dvd_neg.mpr hj_dvd_p)
              have := Nat.le_of_dvd (by omega) hnat; omega
      have hbad_exists : ∀ j : Fin h, ∃ u ∈ P, ¬bad u j := by
        intro j
        -- In each column `c : Fin 6`, at most one `u ∈ P` with `u.1 = c` can satisfy `bad u j`!
        have hcol_atmost1 : ∀ c : Fin 6, ∀ i1 i2, (c, i1) ∈ P → (c, i2) ∈ P →
            bad (c, i1) j → bad (c, i2) j → i1 = i2 := by
          intro c i1 i2 h1P h2P hb1 hb2
          have ⟨hr1, hr3⟩ := hcolR_bounds c
          by_cases hpq : p ∣ q
          · exfalso
            have hpqZ : (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast hpq
            dsimp [bad] at hb1
            split_ifs at hb1
            · have h2r := (dvd_add_right (dvd_mul_of_dvd_left hpqZ _)).mp hb1
              have h2rn : p ∣ 2 * colR c := Int.ofNat_dvd.mp (by exact_mod_cast h2r)
              have := Nat.le_of_dvd (by omega) h2rn; omega
            · have h2r := (dvd_sub_right (dvd_mul_of_dvd_left hpqZ _)).mp hb1
              have h2rn : p ∣ 2 * colR c := Int.ofNat_dvd.mp (by exact_mod_cast h2r)
              have := Nat.le_of_dvd (by omega) h2rn; omega
          · by_contra hne
            have hp1 := hpair_props (c, i1) h1P
            have hp2 := hpair_props (c, i2) h2P
            have hA1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hp1.2.1).1
            have hB1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hp1.2.2.1).1
            have hA2 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hp2.2.1).1
            have hB2 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hp2.2.2.1).1
            have hsub : (p : ℤ) ∣ (q : ℤ) * (((pairA (c, i1) + pairB (c, i1) : ℕ) : ℤ) - ((pairA (c, i2) + pairB (c, i2) : ℕ) : ℤ)) := by
              have hid : (q : ℤ) * (((pairA (c, i1) + pairB (c, i1) : ℕ) : ℤ) - ((pairA (c, i2) + pairB (c, i2) : ℕ) : ℤ)) =
                  (if colPos c then (q : ℤ) * ((pairA (c, i1) : ℤ) + pairB (c, i1) - (j.val + 1)) + 2 * (colR c : ℤ)
                   else (q : ℤ) * ((pairA (c, i1) : ℤ) + pairB (c, i1) - (j.val + 1)) - 2 * (colR c : ℤ)) -
                  (if colPos c then (q : ℤ) * ((pairA (c, i2) : ℤ) + pairB (c, i2) - (j.val + 1)) + 2 * (colR c : ℤ)
                   else (q : ℤ) * ((pairA (c, i2) : ℤ) + pairB (c, i2) - (j.val + 1)) - 2 * (colR c : ℤ)) := by
                split_ifs <;> push_cast <;> ring
              rw [hid]; exact dvd_sub hb1 hb2
            have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
            rcases hp_int.dvd_or_dvd hsub with hqp | hsum_dvd
            · exact hpq (Int.ofNat_dvd.mp hqp)
            · have hl1 : 2 * i1 + 1 < (remList c).length := hp1.1
              have hl2 : 2 * i2 + 1 < (remList c).length := hp2.1
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hA_lt : pairA (c, i1) < pairA (c, i2) := by
                  dsimp [pairA]
                  rw [List.getD_eq_getElem _ _ (by omega : 2 * i1 < (remList c).length),
                      List.getD_eq_getElem _ _ (by omega : 2 * i2 < (remList c).length)]
                  exact hremList_lt c (2 * i1) (2 * i2) (by omega) (by omega) (by omega)
                have hB_lt : pairB (c, i1) < pairB (c, i2) := by
                  dsimp [pairB]
                  rw [List.getD_eq_getElem _ _ hl1, List.getD_eq_getElem _ _ hl2]
                  exact hremList_lt c (2 * i1 + 1) (2 * i2 + 1) hl1 hl2 (by omega)
                have hnat : p ∣ ((pairA (c, i2) + pairB (c, i2)) - (pairA (c, i1) + pairB (c, i1))) :=
                  Int.ofNat_dvd.mp (by
                    have : (((pairA (c, i2) + pairB (c, i2)) - (pairA (c, i1) + pairB (c, i1)) : ℕ) : ℤ) =
                        -(((pairA (c, i1) + pairB (c, i1) : ℕ) : ℤ) - ((pairA (c, i2) + pairB (c, i2) : ℕ) : ℤ)) := by
                      zify [show pairA (c, i1) + pairB (c, i1) ≤ pairA (c, i2) + pairB (c, i2) by omega]; ring
                    rw [this]; exact dvd_neg.mpr hsum_dvd)
                have := Nat.le_of_dvd (by omega) hnat; omega
              · have hA_lt : pairA (c, i2) < pairA (c, i1) := by
                  dsimp [pairA]
                  rw [List.getD_eq_getElem _ _ (by omega : 2 * i2 < (remList c).length),
                      List.getD_eq_getElem _ _ (by omega : 2 * i1 < (remList c).length)]
                  exact hremList_lt c (2 * i2) (2 * i1) (by omega) (by omega) (by omega)
                have hB_lt : pairB (c, i2) < pairB (c, i1) := by
                  dsimp [pairB]
                  rw [List.getD_eq_getElem _ _ hl2, List.getD_eq_getElem _ _ hl1]
                  exact hremList_lt c (2 * i2 + 1) (2 * i1 + 1) hl2 hl1 (by omega)
                have hnat : p ∣ ((pairA (c, i1) + pairB (c, i1)) - (pairA (c, i2) + pairB (c, i2))) :=
                  Int.ofNat_dvd.mp (by
                    have : (((pairA (c, i1) + pairB (c, i1)) - (pairA (c, i2) + pairB (c, i2)) : ℕ) : ℤ) =
                        ((pairA (c, i1) + pairB (c, i1) : ℕ) : ℤ) - ((pairA (c, i2) + pairB (c, i2) : ℕ) : ℤ) := by
                      zify [show pairA (c, i2) + pairB (c, i2) ≤ pairA (c, i1) + pairB (c, i1) by omega]
                    rwa [this])
                have := Nat.le_of_dvd (by omega) hnat; omega
        -- Therefore `P.filter (fun u => bad u j)` injects into `Fin 6` via `Prod.fst`, so has card `≤ 6 < 9 ≤ P.card`!
        letI : DecidablePred (fun u => bad u j) := Classical.decPred _
        have hbad_le6 : (P.filter (fun u => bad u j)).card ≤ 6 := by
          have hinj : Set.InjOn Prod.fst (P.filter (fun u => bad u j) : Set (Fin 6 × ℕ)) := by
            intro u1 hu1 u2 hu2 heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hu1 hu2
            rcases u1 with ⟨c1, i1⟩; rcases u2 with ⟨c2, i2⟩
            dsimp at heq; subst heq
            exact congrArg (c1, ·) (hcol_atmost1 c1 i1 i2 hu1.1 hu2.1 hu1.2 hu2.2)
          calc (P.filter (fun u => bad u j)).card
              = ((P.filter (fun u => bad u j)).image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = 6 := by simp
        have hgood_pos : 0 < (P.filter (fun u => ¬bad u j)).card := by
          have := Finset.card_filter_add_card_filter_not (s := P) (p := fun u => bad u j)
          omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hgood_pos
        exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
      obtain ⟨matchF, hmatch_inj, hmatch_spec⟩ := match_avoid_one h P bad hP_ge_h hbad_uniq hbad_exists
      -- Build the 3-step sets `T_j = {(j+1)*q, colVal u (pairA u), colVal u (pairB u)}` for `j : Fin h`!
      let tripleSet (j : Fin h) : Finset (Fin (p * q)) :=
        let u := matchF j
        {((((j.val + 1) * q : ℕ) : Fin (p * q))),
         ((colVal u.1 (pairA u) : Fin (p * q))),
         ((colVal u.1 (pairB u) : Fin (p * q)))}
      have hdecomp_triple : ∀ j : Fin h, StepDecomp (p * q) (tripleSet j) := by
        intro j
        let u := matchF j
        have huP : u ∈ P := (hmatch_spec j).1
        have hungood : ¬bad u j := (hmatch_spec j).2
        have hpp := hpair_props u huP
        have hAI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hpp.2.1).1
        have hBI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hpp.2.2.1).1
        have ⟨hr1, hr3⟩ := hcolR_bounds u.1
        dsimp [tripleSet]
        apply StepDecomp.triple_3step hp hp_odd hq_odd hq_ge_p hcop_pm1
          (j.val + 1) (pairA u) (pairB u) (by omega) (by omega) hAI.1 (by omega) hpp.2.2.2
          (colR u.1) (by omega) (hcolR_cop_q u.1)
          (colVal u.1 (pairA u)) (colVal u.1 (pairB u))
          (hcolVal_lt u.1 (pairA u) hAI.1 hAI.2) (hcolVal_lt u.1 (pairB u) hBI.1 hBI.2)
        · dsimp [colVal]; split_ifs
          · left; rfl
          · right; have : colR u.1 ≤ pairA u * q := by nlinarith
            omega
        · dsimp [colVal]; split_ifs
          · left; rfl
          · right; have : colR u.1 ≤ pairB u * q := by nlinarith
            omega
        · dsimp [colVal]; split_ifs
          · left; exact ⟨rfl, rfl⟩
          · right
            have : colR u.1 ≤ pairA u * q := by nlinarith
            have : colR u.1 ≤ pairB u * q := by nlinarith
            omega
        · dsimp [bad] at hungood
          dsimp [colVal]
          by_cases hpos : colPos u.1 = true
          · rw [if_pos hpos] at hungood
            simp only [hpos, ↓reduceIte] at hungood ⊢
            exact hungood
          · rw [if_neg hpos] at hungood
            have hne : pairA u * q - colR u.1 ≠ pairA u * q + colR u.1 := by
              have : colR u.1 ≤ pairA u * q :=
                le_trans (by omega : colR u.1 ≤ 1 * q) (Nat.mul_le_mul_right q hAI.1)
              omega
            simp only [hpos, Bool.false_eq_true, ↓reduceIte, hne] at hungood ⊢
            exact hungood
      -- All `tripleSet j` are pairwise disjoint!
      have htriple_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin h)) : Set (Fin h)) tripleSet := by
        intro j1 _ j2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        let u1 := matchF j1
        let u2 := matchF j2
        have hu12 : u1 ≠ u2 := fun h => hne (hmatch_inj h)
        have hp1 := hpair_props u1 (hmatch_spec j1).1
        have hp2 := hpair_props u2 (hmatch_spec j2).1
        have hA1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hp1.2.1).1
        have hB1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hp1.2.2.1).1
        have hA2 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hp2.2.1).1
        have hB2 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hp2.2.2.1).1
        have hne_q_col : ∀ (m : ℕ) (c : Fin 6) (a : ℕ), 1 ≤ a → a ≤ h →
            ((m * q : ℕ) : Fin (p * q)) ≠ (colVal c a : Fin (p * q)) := by
          intro m c a ha1 hah heq
          have hp_eq := congrArg proj heq
          have h0 : proj (p := p) (q := q) ((m * q : ℕ) : Fin (p * q)) = 0 := proj_mul_q m
          rw [h0] at hp_eq
          have hmod0 : colVal c a % q = 0 := by
            have := congrArg Fin.val hp_eq.symm
            simp only [proj, Fin.val_natCast, Fin.val_zero, Nat.mod_mod_of_dvd _ (dvd_mul_left q p)] at this
            exact this
          have hcop := hcolVal_cop_q c a ha1
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod0] at hcop
          simp at hcop; omega
        have hidx_ne : ∀ (i1 i2 : ℕ) (c : Fin 6), (c, i1) ∈ P → (c, i2) ∈ P → i1 ≠ i2 →
            pairA (c, i1) ≠ pairA (c, i2) ∧ pairA (c, i1) ≠ pairB (c, i2) ∧
            pairB (c, i1) ≠ pairA (c, i2) ∧ pairB (c, i1) ≠ pairB (c, i2) := by
          intro i1 i2 c hP1 hP2 hi
          have l1 := (hpair_props (c, i1) hP1).1
          have l2 := (hpair_props (c, i2) hP2).1
          have hnd := List.pairwise_iff_getElem.mp ((remCol c).sort_nodup (· ≤ ·))
          have hne_idx : ∀ p1 p2, (hp1 : p1 < (remList c).length) → (hp2 : p2 < (remList c).length) →
              p1 ≠ p2 → (remList c)[p1] ≠ (remList c)[p2] := by
            intro p1 p2 hp1 hp2 hp12
            rcases lt_or_gt_of_ne hp12 with h | h
            · exact hnd p1 p2 hp1 hp2 h
            · exact (hnd p2 p1 hp2 hp1 h).symm
          dsimp only at l1 l2
          dsimp [pairA, pairB]
          rw [List.getD_eq_getElem _ _ (by omega : 2 * i1 < (remList c).length),
              List.getD_eq_getElem _ _ (by omega : 2 * i2 < (remList c).length),
              List.getD_eq_getElem _ _ l1, List.getD_eq_getElem _ _ l2]
          exact ⟨hne_idx _ _ _ _ (by omega), hne_idx _ _ _ _ (by omega),
                 hne_idx _ _ _ _ (by omega), hne_idx _ _ _ _ (by omega)⟩
        simp only [tripleSet, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
        · have hv := congrArg Fin.val h
          have hj1_lt : (j1.val + 1) * q < p * q :=
            Nat.mul_lt_mul_of_pos_right (by have := j1.isLt; omega) (by omega)
          have hj2_lt : (j2.val + 1) * q < p * q :=
            Nat.mul_lt_mul_of_pos_right (by have := j2.isLt; omega) (by omega)
          simp only [Fin.val_natCast, Nat.mod_eq_of_lt hj1_lt, Nat.mod_eq_of_lt hj2_lt] at hv
          have heq12 : j1.val + 1 = j2.val + 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) hv
          exact hne (Fin.ext (by omega))
        · exact hne_q_col _ _ _ hA2.1 hA2.2 h
        · exact hne_q_col _ _ _ hB2.1 hB2.2 h
        · exact hne_q_col _ _ _ hA1.1 hA1.2 h.symm
        · have ⟨hc, ha⟩ := hcolVal_inj u1.1 u2.1 _ _ hA1.1 hA1.2 hA2.1 hA2.2 h
          have hi : u1.2 ≠ u2.2 := fun hi => hu12 (Prod.ext hc hi)
          have hu1_eq : (u2.1, u1.2) = u1 := Prod.ext hc.symm rfl
          have hu2_eq : (u2.1, u2.2) = u2 := rfl
          have hP1 : (u2.1, u1.2) ∈ P := hu1_eq.symm ▸ (hmatch_spec j1).1
          have hP2 : (u2.1, u2.2) ∈ P := (hmatch_spec j2).1
          exact (hidx_ne u1.2 u2.2 u2.1 hP1 hP2 hi).1 (by rw [hu1_eq, hu2_eq]; exact ha)
        · have ⟨hc, ha⟩ := hcolVal_inj u1.1 u2.1 _ _ hA1.1 hA1.2 hB2.1 hB2.2 h
          have hi : u1.2 ≠ u2.2 := fun hi => hu12 (Prod.ext hc hi)
          have hu1_eq : (u2.1, u1.2) = u1 := Prod.ext hc.symm rfl
          have hu2_eq : (u2.1, u2.2) = u2 := rfl
          have hP1 : (u2.1, u1.2) ∈ P := hu1_eq.symm ▸ (hmatch_spec j1).1
          have hP2 : (u2.1, u2.2) ∈ P := (hmatch_spec j2).1
          exact (hidx_ne u1.2 u2.2 u2.1 hP1 hP2 hi).2.1 (by rw [hu1_eq, hu2_eq]; exact ha)
        · exact hne_q_col _ _ _ hB1.1 hB1.2 h.symm
        · have ⟨hc, ha⟩ := hcolVal_inj u1.1 u2.1 _ _ hB1.1 hB1.2 hA2.1 hA2.2 h
          have hi : u1.2 ≠ u2.2 := fun hi => hu12 (Prod.ext hc hi)
          have hu1_eq : (u2.1, u1.2) = u1 := Prod.ext hc.symm rfl
          have hu2_eq : (u2.1, u2.2) = u2 := rfl
          have hP1 : (u2.1, u1.2) ∈ P := hu1_eq.symm ▸ (hmatch_spec j1).1
          have hP2 : (u2.1, u2.2) ∈ P := (hmatch_spec j2).1
          exact (hidx_ne u1.2 u2.2 u2.1 hP1 hP2 hi).2.2.1 (by rw [hu1_eq, hu2_eq]; exact ha)
        · have ⟨hc, ha⟩ := hcolVal_inj u1.1 u2.1 _ _ hB1.1 hB1.2 hB2.1 hB2.2 h
          have hi : u1.2 ≠ u2.2 := fun hi => hu12 (Prod.ext hc hi)
          have hu1_eq : (u2.1, u1.2) = u1 := Prod.ext hc.symm rfl
          have hu2_eq : (u2.1, u2.2) = u2 := rfl
          have hP1 : (u2.1, u1.2) ∈ P := hu1_eq.symm ▸ (hmatch_spec j1).1
          have hP2 : (u2.1, u2.2) ∈ P := (hmatch_spec j2).1
          exact (hidx_ne u1.2 u2.2 u2.1 hP1 hP2 hi).2.2.2 (by rw [hu1_eq, hu2_eq]; exact ha)
      -- Assemble Part B = (badPairs) ∪ (triples) ∪ (leftover units from remCol)!
      let B_bad : Finset (Fin (p * q)) :=
        Finset.univ.biUnion (fun c : Fin 6 => (badPairIdx c).image (fun a => (colVal c a : Fin (p * q))))
      let B_tri : Finset (Fin (p * q)) := Finset.univ.biUnion tripleSet
      let B_cols_all : Finset (Fin (p * q)) :=
        Finset.univ.biUnion (fun c : Fin 6 => (Finset.Icc 1 h).image (fun a => (colVal c a : Fin (p * q))))
      let B_col0 : Finset (Fin (p * q)) :=
        (Finset.Icc 1 h).image (fun j => (((j * q : ℕ) : Fin (p * q))))
      let B_all : Finset (Fin (p * q)) := B_cols_all ∪ B_col0
      let B_units : Finset (Fin (p * q)) := B_all \ (B_bad ∪ B_tri)
      have hB_bad_decomp : StepDecomp (p * q) B_bad := by
        dsimp only [B_bad]
        apply hdecomp_biUnion
        · intro c1 _ c2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_image] at hx1 hx2
          obtain ⟨a1, ha1, rfl⟩ := hx1
          obtain ⟨a2, ha2, heq⟩ := hx2
          have h1 := Finset.mem_Icc.mp (hbadPair_sub c1 ha1)
          have h2 := Finset.mem_Icc.mp (hbadPair_sub c2 ha2)
          exact hne (hcolVal_inj c1 c2 a1 a2 h1.1 h1.2 h2.1 h2.2 heq.symm).1
        · intro c _; exact hdecomp_badPair c
      have hB_tri_decomp : StepDecomp (p * q) B_tri := by
        dsimp only [B_tri]
        exact hdecomp_biUnion Finset.univ tripleSet htriple_disj (fun j _ => hdecomp_triple j)
      have hB_bad_tri_disj : Disjoint B_bad B_tri := by
        rw [Finset.disjoint_left]
        intro x hxB hxT
        simp only [B_bad, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hxB
        simp only [B_tri, Finset.mem_biUnion, Finset.mem_univ, true_and, tripleSet,
          Finset.mem_insert, Finset.mem_singleton] at hxT
        obtain ⟨c, a, ha, rfl⟩ := hxB
        obtain ⟨j, hjx⟩ := hxT
        have haI := Finset.mem_Icc.mp (hbadPair_sub c ha)
        let u := matchF j
        have hpp := hpair_props u (hmatch_spec j).1
        have hAI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hpp.2.1).1
        have hBI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hpp.2.2.1).1
        rcases hjx with h | h | h
        · have hp_eq := congrArg proj h
          rw [proj_mul_q (j.val + 1)] at hp_eq
          have hmod0 : colVal c a % q = 0 := by
            have := congrArg Fin.val hp_eq
            simp only [proj, Fin.val_natCast, Fin.val_zero, Nat.mod_mod_of_dvd _ (dvd_mul_left q p)] at this
            exact this
          have hcop := hcolVal_cop_q c a haI.1
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod0] at hcop
          simp at hcop; omega
        · have ⟨hc, ha_eq⟩ := hcolVal_inj c u.1 a (pairA u) haI.1 haI.2 hAI.1 hAI.2 h
          subst hc; subst ha_eq
          exact (Finset.mem_sdiff.mp hpp.2.1).2 ha
        · have ⟨hc, ha_eq⟩ := hcolVal_inj c u.1 a (pairB u) haI.1 haI.2 hBI.1 hBI.2 h
          subst hc; subst ha_eq
          exact (Finset.mem_sdiff.mp hpp.2.2.1).2 ha
      have hB_units_decomp : StepDecomp (p * q) B_units := by
        apply hdecomp_units
        intro x hx
        have hxA : x ∈ B_all := (Finset.mem_sdiff.mp hx).1
        have hxN : x ∉ B_bad ∪ B_tri := (Finset.mem_sdiff.mp hx).2
        simp only [B_all, Finset.mem_union] at hxA
        rcases hxA with hxCol | hx0
        · simp only [B_cols_all, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hxCol
          obtain ⟨c, a, haI, rfl⟩ := hxCol
          have haI' := Finset.mem_Icc.mp haI
          have haRem : a ∈ remCol c := by
            refine Finset.mem_sdiff.mpr ⟨haI, fun haBad => hxN (Finset.mem_union_left _ ?_)⟩
            simp only [B_bad, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨c, a, haBad, rfl⟩
          have hnd_p : ¬(p ∣ colVal c a) := hremCol_ndvd_p c a haRem
          have hval : (colVal c a : Fin (p * q)).val = colVal c a := by
            simp [Nat.mod_eq_of_lt (hcolVal_lt c a haI'.1 haI'.2)]
          rw [hval]
          exact Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr hnd_p).symm (hcolVal_cop_q c a haI'.1)
        · exfalso
          simp only [B_col0, Finset.mem_image, Finset.mem_Icc] at hx0
          obtain ⟨j, ⟨hj1, hjh⟩, rfl⟩ := hx0
          apply hxN
          refine Finset.mem_union_right _ ?_
          simp only [B_tri, Finset.mem_biUnion, Finset.mem_univ, true_and, tripleSet,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨⟨j - 1, by omega⟩, Or.inl (by dsimp; rw [show j - 1 + 1 = j by omega])⟩
      have hB_sub : B_bad ∪ B_tri ⊆ B_all := by
        intro x hx
        simp only [Finset.mem_union] at hx
        rcases hx with hxB | hxT
        · refine Finset.mem_union_left _ ?_
          simp only [B_bad, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hxB
          obtain ⟨c, a, ha, rfl⟩ := hxB
          simp only [B_cols_all, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨c, a, hbadPair_sub c ha, rfl⟩
        · simp only [B_tri, Finset.mem_biUnion, Finset.mem_univ, true_and, tripleSet,
            Finset.mem_insert, Finset.mem_singleton] at hxT
          obtain ⟨j, rfl | rfl | rfl⟩ := hxT
          · refine Finset.mem_union_right _ ?_
            simp only [B_col0, Finset.mem_image, Finset.mem_Icc]
            exact ⟨j.val + 1, ⟨by omega, by omega⟩, rfl⟩
          · refine Finset.mem_union_left _ ?_
            have hpp := hpair_props (matchF j) (hmatch_spec j).1
            simp only [B_cols_all, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨(matchF j).1, pairA (matchF j), (Finset.mem_sdiff.mp hpp.2.1).1, rfl⟩
          · refine Finset.mem_union_left _ ?_
            have hpp := hpair_props (matchF j) (hmatch_spec j).1
            simp only [B_cols_all, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨(matchF j).1, pairB (matchF j), (Finset.mem_sdiff.mp hpp.2.2.1).1, rfl⟩
      have hB_decomp : StepDecomp (p * q) B_all := by
        have hun : (B_bad ∪ B_tri) ∪ B_units = B_all := Finset.union_sdiff_of_subset hB_sub
        rw [← hun]
        exact StepDecomp.union Finset.disjoint_sdiff (StepDecomp.union hB_bad_tri_disj hB_bad_decomp hB_tri_decomp) hB_units_decomp
      -- Finally, combine Part A1, Part A2, and Part B into `S_set (p * q)`!
      let A1_set : Finset (Fin (p * q)) :=
        ((S_set q) ×ˢ Finset.range (h + 1)).image (fun aj : Fin q × ℕ => ((aj.1.val + aj.2 * q : ℕ) : Fin (p * q)))
      let A2_set : Finset (Fin (p * q)) :=
        (((S_set q).image (-·)) ×ˢ Finset.range h).image (fun aj : Fin q × ℕ => ((aj.1.val + aj.2 * q : ℕ) : Fin (p * q)))
      -- Characterize `A1_set`, `A2_set`, `B_all` via `x.val % q`!
      have hA1_mem : ∀ x : Fin (p * q), x ∈ A1_set ↔
          4 ≤ x.val ∧ x.val ≤ (p * q - 1) / 2 ∧ 4 ≤ x.val % q ∧ x.val % q ≤ (q - 1) / 2 := by
        intro x
        simp only [A1_set, Finset.mem_image, Finset.mem_product, Finset.mem_range, S_set, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨a, j⟩, ⟨⟨r, ⟨hr1, hr2⟩, rfl⟩, hj⟩, rfl⟩
          have hr_lt : r < q := by omega
          have hval_r : (r : Fin q).val = r := by simp [Nat.mod_eq_of_lt hr_lt]
          have hsum_le : r + j * q ≤ (p * q - 1) / 2 := by
            have hj' : j ≤ h := Nat.lt_succ_iff.mp hj
            have h1 : j * q ≤ h * q := Nat.mul_le_mul_right q hj'
            have h2 : p * q = 2 * (h * q) + q := by rw [hp_eq_2h1]; ring
            omega
          have hsum_lt : r + j * q < p * q := by omega
          simp only [hval_r, Fin.val_natCast, Nat.mod_eq_of_lt hsum_lt]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          omega
        · rintro ⟨hx4, hxhi, hm4, hmhi⟩
          let r := x.val % q
          let j := x.val / q
          have hj_le : j ≤ h := by
            have : j * q + r = x.val := by rw [mul_comm]; exact Nat.div_add_mod x.val q
            have : 2 * (j * q + r) < p * q := by omega
            nlinarith
          refine ⟨⟨(r : Fin q), j⟩, ⟨⟨r, ⟨hm4, hmhi⟩, rfl⟩, by omega⟩, ?_⟩
          apply Fin.ext
          have hr_lt : r < q := Nat.mod_lt _ (by omega)
          simp only [Fin.val_natCast, Nat.mod_eq_of_lt hr_lt]
          have hdiv : r + j * q = x.val := by dsimp [r, j]; rw [add_comm, mul_comm]; exact Nat.div_add_mod x.val q
          rw [hdiv, Nat.mod_eq_of_lt x.isLt]
      have hA2_mem : ∀ x : Fin (p * q), x ∈ A2_set ↔
          4 ≤ x.val ∧ x.val ≤ (p * q - 1) / 2 ∧ (q + 1) / 2 ≤ x.val % q ∧ x.val % q ≤ q - 4 := by
        intro x
        simp only [A2_set, Finset.mem_image, Finset.mem_product, Finset.mem_range, S_set, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨a, j⟩, ⟨⟨b, ⟨r, ⟨hr1, hr2⟩, rfl⟩, rfl⟩, hj⟩, rfl⟩
          have hr_lt : r < q := by omega
          have hneg_val : (-(r : Fin q)).val = q - r := by
            have h1 : (r : Fin q).val = r := by simp [Nat.mod_eq_of_lt hr_lt]
            have hne0 : (r : Fin q) ≠ 0 := by intro h; have := congrArg Fin.val h; simp [h1] at this; omega
            rw [fin_val_neg_of_ne_zero (r : Fin q) (by omega), h1]
          have hsum_le : (q - r) + j * q ≤ (p * q - 1) / 2 := by
            have hj' : j + 1 ≤ h := hj
            have h1 : (j + 1) * q ≤ h * q := Nat.mul_le_mul_right q hj'
            have h2 : p * q = 2 * (h * q) + q := by rw [hp_eq_2h1]; ring
            have h3 : (j + 1) * q = q + j * q := by ring
            omega
          have hsum_lt : (q - r) + j * q < p * q := by omega
          simp only [hneg_val, Fin.val_natCast, Nat.mod_eq_of_lt hsum_lt]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : q - r < q)]
          omega
        · rintro ⟨hx4, hxhi, hmlo, hmhi⟩
          let rem := x.val % q
          let r := q - rem
          let j := x.val / q
          have hj_lt : j < h := by
            have hdiv : j * q + rem = x.val := by rw [mul_comm]; exact Nat.div_add_mod x.val q
            by_contra hge
            have h1 : h * q ≤ j * q := Nat.mul_le_mul_right q (by omega)
            have h2 : p * q = 2 * (h * q) + q := by rw [hp_eq_2h1]; ring
            have hrem_lo : (q + 1) / 2 ≤ rem := hmlo
            omega
          have hr_bounds : 4 ≤ r ∧ r ≤ (q - 1) / 2 := by omega
          have hneg_val : (-(r : Fin q)).val = rem := by
            have h1 : (r : Fin q).val = r := by simp [Nat.mod_eq_of_lt (by omega : r < q)]
            rw [fin_val_neg_of_ne_zero (r : Fin q) (by omega), h1]; omega
          refine ⟨⟨-(r : Fin q), j⟩, ⟨⟨(r : Fin q), ⟨r, hr_bounds, rfl⟩, rfl⟩, hj_lt⟩, ?_⟩
          apply Fin.ext
          simp only [hneg_val, Fin.val_natCast]
          have hdiv : rem + j * q = x.val := by dsimp [rem, j]; rw [add_comm, mul_comm]; exact Nat.div_add_mod x.val q
          rw [hdiv, Nat.mod_eq_of_lt x.isLt]
      have hB_mem : ∀ x : Fin (p * q), x ∈ B_all ↔
          4 ≤ x.val ∧ x.val ≤ (p * q - 1) / 2 ∧ (x.val % q ≤ 3 ∨ q - 3 ≤ x.val % q) := by
        intro x
        constructor
        · intro hx
          simp only [B_all, B_cols_all, B_col0, Finset.mem_union, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc] at hx
          rcases hx with ⟨c, a, ⟨ha1, hah⟩, rfl⟩ | ⟨j, ⟨hj1, hjh⟩, rfl⟩
          · have hb := hcolVal_bounds c a ha1 hah
            have hlt := hcolVal_lt c a ha1 hah
            have ⟨hr1, hr3⟩ := hcolR_bounds c
            simp only [Fin.val_natCast, Nat.mod_eq_of_lt hlt]
            refine ⟨hb.1, hb.2, ?_⟩
            dsimp [colVal]
            split_ifs
            · left; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
            · right
              have he : a * q - colR c = (a - 1) * q + (q - colR c) := by
                have hcr_le : colR c ≤ a * q :=
                  le_trans (by omega : colR c ≤ 1 * q) (Nat.mul_le_mul_right q ha1)
                zify [ha1, show colR c ≤ q by omega, hcr_le]; ring
              rw [he, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
          · have hlt : j * q < p * q := by nlinarith
            have hle : j * q ≤ (p * q - 1) / 2 := by
              have : 2 * (j * q) + 1 ≤ p * q := by nlinarith
              omega
            simp only [Fin.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_mod_left]
            exact ⟨by nlinarith, hle, Or.inl (by omega)⟩
        · rintro ⟨hx4, hxhi, hrem⟩
          set rem := x.val % q
          set j := x.val / q
          have hdiv : j * q + rem = x.val := by rw [mul_comm]; exact Nat.div_add_mod x.val q
          rcases hrem with hle3 | hge3
          · by_cases hrem0 : rem = 0
            · refine Finset.mem_union_right _ ?_
              simp only [B_col0, Finset.mem_image, Finset.mem_Icc]
              have hj1 : 1 ≤ j := by
                rcases Nat.eq_zero_or_pos j with h0 | hpos
                · rw [h0, zero_mul, hrem0, add_zero] at hdiv; omega
                · exact hpos
              have hjh : j ≤ h := by
                have : 2 * (j * q) < p * q := by omega
                nlinarith
              refine ⟨j, ⟨hj1, hjh⟩, ?_⟩
              apply Fin.ext; simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by nlinarith : j * q < p * q)]
              omega
            · refine Finset.mem_union_left _ ?_
              simp only [B_cols_all, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc]
              have hj1 : 1 ≤ j := by
                rcases Nat.eq_zero_or_pos j with h0 | hpos
                · rw [h0, zero_mul, zero_add] at hdiv; omega
                · exact hpos
              have hjh : j ≤ h := by
                have : 2 * (j * q + rem) < p * q := by omega
                nlinarith
              refine ⟨⟨2 * (rem - 1), by omega⟩, j, ⟨hj1, hjh⟩, ?_⟩
              apply Fin.ext
              have hval_eq : colVal ⟨2 * (rem - 1), by omega⟩ j = x.val := by
                dsimp [colVal, colPos, colR]
                have hmod2 : (2 * (rem - 1)) % 2 = 0 := Nat.mul_mod_right 2 _
                simp only [hmod2, beq_self_eq_true, ↓reduceIte]
                omega
              rw [hval_eq]; simp
          · refine Finset.mem_union_left _ ?_
            simp only [B_cols_all, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc]
            set r := q - rem
            have hr13 : 1 ≤ r ∧ r ≤ 3 := by
              have : rem < q := Nat.mod_lt _ (by omega); omega
            have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
            have hjh : j + 1 ≤ h := by
              by_contra hgt
              have hge_h : h ≤ j := by omega
              have hrem_ge : q - 3 ≤ rem := hge3
              have h1 : h * q ≤ j * q := Nat.mul_le_mul_right q hge_h
              have h2 : p * q = 2 * (h * q) + q := by rw [hp_eq_2h1]; ring
              omega
            refine ⟨⟨2 * (r - 1) + 1, by omega⟩, j + 1, ⟨hj1, hjh⟩, ?_⟩
            apply Fin.ext
            have hval_eq : colVal ⟨2 * (r - 1) + 1, by omega⟩ (j + 1) = x.val := by
              dsimp [colVal, colPos, colR]
              have hmod2 : (2 * (r - 1) + 1) % 2 = 1 := by omega
              simp only [hmod2, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
              have hr_eq : (2 * (r - 1) + 1) / 2 + 1 = r := by omega
              rw [hr_eq]
              have hrem_lt : rem < q := Nat.mod_lt _ (by omega)
              have hr_add : r + rem = q := Nat.sub_add_cancel (le_of_lt hrem_lt)
              have hjq : (j + 1) * q = j * q + q := by ring
              omega
            rw [hval_eq]; simp
      have hdisj_A1A2 : Disjoint A1_set A2_set := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have m1 := (hA1_mem x).mp h1
        have m2 := (hA2_mem x).mp h2
        omega
      have hdisj_AB : Disjoint (A1_set ∪ A2_set) B_all := by
        rw [Finset.disjoint_left]; intro x hA hB
        have mB := (hB_mem x).mp hB
        rcases Finset.mem_union.mp hA with h1 | h2
        · have m1 := (hA1_mem x).mp h1; omega
        · have m2 := (hA2_mem x).mp h2; omega
      have hEq_S : (A1_set ∪ A2_set) ∪ B_all = S_set (p * q) := by
        ext x
        simp only [Finset.mem_union, hA1_mem, hA2_mem, hB_mem, S_set, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ((⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩) | ⟨h1, h2, _⟩) <;>
          exact ⟨x.val, ⟨h1, h2⟩, Fin.ext (by simp)⟩
        · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
          have hlt : n < p * q := by omega
          have hv : (n : Fin (p * q)).val = n := by simp [Nat.mod_eq_of_lt hlt]
          rw [hv]
          have hrem : n % q < q := Nat.mod_lt _ (by omega)
          by_cases h1 : n % q ≤ 3 ∨ q - 3 ≤ n % q
          · right; exact ⟨hn1, hn2, h1⟩
          · left
            by_cases h2 : n % q ≤ (q - 1) / 2
            · left; exact ⟨hn1, hn2, by omega, h2⟩
            · right; exact ⟨hn1, hn2, by omega, by omega⟩
      rw [← hEq_S]
      exact StepDecomp.union hdisj_AB (StepDecomp.union hdisj_A1A2 hA1 hA2) hB_decomp

end DeBruijnOddPacking

/-! ### Packing the `m` `APCycle`s into the `2 * k * m`-word for `OMA.solution` -/

private lemma count_range_add {k : ℕ} (w : ℕ → Fin k) (o L : ℕ) (a : Fin k) :
    (((List.range (o + L)).filter fun i => w i == a).length : ℤ) =
      (((List.range o).filter fun i => w i == a).length : ℤ) +
      (((List.range L).filter fun r => w (o + r) == a).length : ℤ) := by
  have hsplit : List.range (o + L) = List.range o ++ (List.range L).map (o + ·) := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_singleton, List.append_assoc]
  rw [hsplit, List.filter_append, List.length_append, Nat.cast_add, List.filter_map, List.length_map]
  rfl

theorem OMA.solution :
    OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R2_H1_R1.H2 := by
  unfold OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R2_H1_R1.H2
  intro k _ hk h2 h3 h5 h7
  have hodd : k % 2 = 1 := by omega
  have hDecomp := DeBruijnOddPacking.stepDecomp_S_set k (by omega) h2 h3 h5 h7
  obtain ⟨f, hf⟩ := hDecomp
  have hcard : (DeBruijnOddPacking.S_set k).card = (k - 7) / 2 :=
    DeBruijnOddPacking.S_set_card (by omega) hodd
  let m := (k - 7) / 2
  let cyc (j : Fin m) : DeBruijnOddPacking.APCycle k := f (Fin.cast hcard.symm j)
  let π (j : Fin m) (t : ℕ) : Fin k := (fun y => -(cyc j).σ y)^[t] 0
  have hπ0 : ∀ j, π j 0 = 0 := fun _ => rfl
  have hπk : ∀ j, π j k = 0 := fun j => (cyc j).orbit_period
  have hπ_step : ∀ j t, π j (t + 1) - π j t = DeBruijnOddPacking.step (cyc j).σ (π j t) := by
    intro j t
    have h1 : π j (t + 1) = -(cyc j).σ (π j t) := Function.iterate_succ_apply' (fun y => -(cyc j).σ y) t 0
    rw [h1]; dsimp [DeBruijnOddPacking.step]; ring
  have hstep_img : ∀ x : Fin k, Finset.univ.image (fun j : Fin m => DeBruijnOddPacking.step (cyc j).σ x) =
      DeBruijnOddPacking.S_set k := by
    intro x
    rw [← hf x]
    ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hcard.symm j, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hcard i, by simp [cyc]⟩
  have hstep_inj : ∀ x : Fin k, Function.Injective (fun j : Fin m => DeBruijnOddPacking.step (cyc j).σ x) := by
    intro x
    have hcard_eq : (Finset.univ.image (fun j : Fin m => DeBruijnOddPacking.step (cyc j).σ x)).card =
        (Finset.univ : Finset (Fin m)).card := by
      rw [hstep_img x, hcard, Finset.card_univ, Fintype.card_fin]
    exact Finset.injOn_of_card_image_eq hcard_eq |> fun h a b hab =>
      h (Finset.mem_univ a) (Finset.mem_univ b) hab
  -- Define `w : ℕ → Fin k`:
  let w (i : ℕ) : Fin k :=
    if hi : i < (2 * k) * m then
      let j : Fin m := ⟨i / (2 * k), Nat.div_lt_of_lt_mul (by linarith)⟩
      let r := i % (2 * k)
      let t := r / 2
      if r % 2 = 0 then π j t else -(π j t)
    else 0
  have hw_tail : ∀ i ≥ (2 * k) * m, w i = 0 := by
    intro i hi; dsimp [w]; rw [dif_neg (by omega)]
  have hw_block : ∀ (j : Fin m) (t : ℕ), t < k →
      w ((2 * k) * j.val + 2 * t) = π j t ∧
      w ((2 * k) * j.val + 2 * t + 1) = -(π j t) := by
    intro j t ht
    have hlt0 : (2 * k) * j.val + 2 * t < (2 * k) * m := by nlinarith [j.isLt]
    have hlt1 : (2 * k) * j.val + 2 * t + 1 < (2 * k) * m := by nlinarith [j.isLt]
    have h2k_pos : 0 < 2 * k := by omega
    constructor
    · dsimp [w]; rw [dif_pos hlt0]
      have hdiv : ((2 * k) * j.val + 2 * t) / (2 * k) = j.val := by
        rw [Nat.mul_add_div h2k_pos, Nat.div_eq_of_lt (by omega : 2 * t < 2 * k), add_zero]
      have hmod : ((2 * k) * j.val + 2 * t) % (2 * k) = 2 * t := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * t < 2 * k)]
      simp only [hmod, show (2 * t) % 2 = 0 by omega, ↓reduceIte, show (2 * t) / 2 = t by omega]
      congr 1; exact Fin.ext hdiv
    · dsimp [w]; rw [dif_pos hlt1]
      have hdiv : ((2 * k) * j.val + 2 * t + 1) / (2 * k) = j.val := by
        rw [add_assoc, Nat.mul_add_div h2k_pos, Nat.div_eq_of_lt (by omega : 2 * t + 1 < 2 * k), add_zero]
      have hmod : ((2 * k) * j.val + 2 * t + 1) % (2 * k) = 2 * t + 1 := by
        rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * t + 1 < 2 * k)]
      simp only [hmod, show (2 * t + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
        show (2 * t + 1) / 2 = t by omega]
      congr 2; exact Fin.ext hdiv
  have hw_block_zero : ∀ j < m, w ((2 * k) * j) = 0 ∧ w ((2 * k) * j + 1) = 0 := by
    intro j hj
    have h := hw_block ⟨j, hj⟩ 0 (by omega)
    simpa [hπ0] using h
  have hw_block_end : ∀ j : Fin m, w ((2 * k) * j.val + 2 * k) = 0 ∧ w ((2 * k) * j.val + 2 * k + 1) = 0 := by
    intro j
    have heq : (2 * k) * j.val + 2 * k = (2 * k) * (j.val + 1) := by ring
    rw [heq]
    by_cases hlt : j.val + 1 < m
    · exact hw_block_zero (j.val + 1) hlt
    · have hge : (2 * k) * m ≤ (2 * k) * (j.val + 1) := by nlinarith
      exact ⟨hw_tail _ hge, hw_tail _ (by omega)⟩
  have hw_pair_even : ∀ (j : Fin m) (t : ℕ), t < k →
      let o := (2 * k) * j.val
      w (o + 2 * t + 1) - w (o + 2 * t) = -(2 : Fin k) * π j t ∧
      w (o + 2 * t + 2) - w (o + 2 * t + 1) = π j (t + 1) + π j t := by
    intro j t ht
    have h0 := hw_block j t ht
    have hnext : w ((2 * k) * j.val + 2 * t + 2) = π j (t + 1) := by
      by_cases htk : t + 1 < k
      · have h1 := (hw_block j (t + 1) htk).1
        rwa [show (2 * k) * j.val + 2 * (t + 1) = (2 * k) * j.val + 2 * t + 2 by ring] at h1
      · have hteq : t + 1 = k := by omega
        rw [hteq, hπk]
        have := (hw_block_end j).1
        rwa [show (2 * k) * j.val + 2 * t + 2 = (2 * k) * j.val + 2 * k by omega]
    dsimp only
    rw [h0.1, h0.2, hnext]
    exact ⟨by ring, by ring⟩
  have hw_pair_odd : ∀ (j : Fin m) (t : ℕ), t < k →
      let o := (2 * k) * j.val
      w (o + 2 * t + 2) - w (o + 2 * t + 1) = π j (t + 1) + π j t ∧
      w (o + 2 * t + 3) - w (o + 2 * t + 2) = -(2 : Fin k) * π j (t + 1) := by
    intro j t ht
    have h0 := (hw_pair_even j t ht).2
    have hnext0 : w ((2 * k) * j.val + 2 * t + 2) = π j (t + 1) := by
      by_cases htk : t + 1 < k
      · have h1 := (hw_block j (t + 1) htk).1
        rwa [show (2 * k) * j.val + 2 * (t + 1) = (2 * k) * j.val + 2 * t + 2 by ring] at h1
      · have hteq : t + 1 = k := by omega
        rw [hteq, hπk]
        have := (hw_block_end j).1
        rwa [show (2 * k) * j.val + 2 * t + 2 = (2 * k) * j.val + 2 * k by omega]
    have hnext1 : w ((2 * k) * j.val + 2 * t + 3) = -(π j (t + 1)) := by
      by_cases htk : t + 1 < k
      · have h1 := (hw_block j (t + 1) htk).2
        rwa [show (2 * k) * j.val + 2 * (t + 1) + 1 = (2 * k) * j.val + 2 * t + 3 by ring] at h1
      · have hteq : t + 1 = k := by omega
        rw [hteq, hπk, neg_zero]
        have := (hw_block_end j).2
        rwa [show (2 * k) * j.val + 2 * t + 3 = (2 * k) * j.val + 2 * k + 1 by omega]
    refine ⟨h0, ?_⟩
    rw [hnext0, hnext1]; ring
  -- Cancellation of `2` in `Fin k` (since `k` is odd):
  have h2_cancel : ∀ a b : Fin k, -(2 : Fin k) * a = -(2 : Fin k) * b → a = b := by
    intro a b hab
    let inv2 : Fin k := (((k + 1) / 2 : ℕ) : Fin k)
    have h2inv : (2 : Fin k) * inv2 = 1 := DeBruijnOddPacking.fin_two_mul_inv2 hodd (by omega)
    have h2ab : (2 : Fin k) * a = (2 : Fin k) * b := by linear_combination -hab
    calc a = ((2 : Fin k) * inv2) * a := by rw [h2inv, one_mul]
      _ = inv2 * ((2 : Fin k) * a) := by ring
      _ = inv2 * ((2 : Fin k) * b) := by rw [h2ab]
      _ = ((2 : Fin k) * inv2) * b := by ring
      _ = b := by rw [h2inv, one_mul]
  -- Bounds on `s ∈ S_set k`: `4 ≤ s.val ≤ (k - 1)/2`, and `(-s).val = k - s.val ∈ [(k+1)/2, k - 4]`.
  have hS_bounds : ∀ s ∈ DeBruijnOddPacking.S_set k, 4 ≤ s.val ∧ s.val ≤ (k - 1) / 2 := by
    intro s hs
    simp only [DeBruijnOddPacking.S_set, Finset.mem_image, Finset.mem_Icc] at hs
    obtain ⟨n, ⟨h1, h2⟩, rfl⟩ := hs
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : n < k)]
    exact ⟨h1, h2⟩
  have hS_neg_bounds : ∀ s ∈ DeBruijnOddPacking.S_set k, (k + 1) / 2 ≤ (-s).val ∧ (-s).val ≤ k - 4 := by
    intro s hs
    have ⟨h1, h2⟩ := hS_bounds s hs
    rw [DeBruijnOddPacking.fin_val_neg_of_ne_zero s (by omega)]
    omega
  -- Helper: decompose any `i < 2 * k * m` into `(j, t, parity)`!
  have hdecomp_idx : ∀ i < (2 * k) * m, ∃ (j : Fin m) (t : ℕ), t < k ∧
      (i = (2 * k) * j.val + 2 * t ∨ i = (2 * k) * j.val + 2 * t + 1) := by
    intro i hi
    let j : Fin m := ⟨i / (2 * k), Nat.div_lt_of_lt_mul (by linarith)⟩
    let r := i % (2 * k)
    have hr : r < 2 * k := Nat.mod_lt i (by omega)
    have hdiv : (2 * k) * j.val + r = i := Nat.div_add_mod i (2 * k)
    refine ⟨j, r / 2, by omega, ?_⟩
    by_cases hp : r % 2 = 0
    · left; omega
    · right; omega
  have hm_pos : 0 < m := by dsimp [m]; omega
  refine ⟨w, (hw_block_zero 0 hm_pos).1, (hw_block_zero 0 hm_pos).2, hw_tail, ?_, ?_, ?_⟩
  · -- Injectivity of `i ↦ (d i, d (i + 1))` on `Set.Iio ((2 * k) * m)`!
    intro i1 hi1 i2 hi2 heq
    change i1 < (2 * k) * m at hi1
    change i2 < (2 * k) * m at hi2
    obtain ⟨j1, t1, ht1, hcase1⟩ := hdecomp_idx i1 hi1
    obtain ⟨j2, t2, ht2, hcase2⟩ := hdecomp_idx i2 hi2
    have hmem_step : ∀ (j : Fin m) (x : Fin k), DeBruijnOddPacking.step (cyc j).σ x ∈ DeBruijnOddPacking.S_set k := by
      intro j x
      rw [← hstep_img x]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    rcases hcase1 with rfl | rfl <;> rcases hcase2 with rfl | rfl
    · -- Both even!
      have hp1 := hw_pair_even j1 t1 ht1
      have hp2 := hw_pair_even j2 t2 ht2
      have h1 : -(2 : Fin k) * π j1 t1 = -(2 : Fin k) * π j2 t2 := by
        have := congrArg Prod.fst heq; dsimp at this; rwa [hp1.1, hp2.1] at this
      have h2' : π j1 (t1 + 1) + π j1 t1 = π j2 (t2 + 1) + π j2 t2 := by
        have := congrArg Prod.snd heq; dsimp at this
        rw [show (2 * k) * j1.val + 2 * t1 + 1 + 1 = (2 * k) * j1.val + 2 * t1 + 2 by omega,
            show (2 * k) * j2.val + 2 * t2 + 1 + 1 = (2 * k) * j2.val + 2 * t2 + 2 by omega,
            hp1.2, hp2.2] at this
        exact this
      have hx_eq : π j1 t1 = π j2 t2 := h2_cancel _ _ h1
      have hnext_eq : π j1 (t1 + 1) = π j2 (t2 + 1) := by linear_combination h2' - hx_eq
      have hst_eq : DeBruijnOddPacking.step (cyc j1).σ (π j1 t1) = DeBruijnOddPacking.step (cyc j2).σ (π j1 t1) := by
        rw [← hπ_step j1 t1, hx_eq, ← hπ_step j2 t2, hnext_eq]
      have hj_eq : j1 = j2 := hstep_inj (π j1 t1) hst_eq
      subst hj_eq
      have ht_eq : (⟨t1, ht1⟩ : Fin k) = ⟨t2, ht2⟩ := (cyc j1).orbit_bijective.1 hx_eq
      have : t1 = t2 := congrArg Fin.val ht_eq
      subst this; rfl
    · -- `i1` even (sum in `S`), `i2` odd (sum in `-S`): impossible!
      exfalso
      have hp1 := hw_pair_even j1 t1 ht1
      have hp2 := hw_pair_odd j2 t2 ht2
      have hsum := congrArg (fun p : Fin k × Fin k => p.1 + p.2) heq
      dsimp at hsum
      have hl : (w ((2 * k) * j1.val + 2 * t1 + 1) - w ((2 * k) * j1.val + 2 * t1)) +
          (w ((2 * k) * j1.val + 2 * t1 + 1 + 1) - w ((2 * k) * j1.val + 2 * t1 + 1)) =
          DeBruijnOddPacking.step (cyc j1).σ (π j1 t1) := by
        rw [hp1.1, show (2 * k) * j1.val + 2 * t1 + 1 + 1 = (2 * k) * j1.val + 2 * t1 + 2 by omega,
          hp1.2, ← hπ_step j1 t1]; ring
      have hr : (w ((2 * k) * j2.val + 2 * t2 + 1 + 1) - w ((2 * k) * j2.val + 2 * t2 + 1)) +
          (w ((2 * k) * j2.val + 2 * t2 + 1 + 1 + 1) - w ((2 * k) * j2.val + 2 * t2 + 1 + 1)) =
          -(DeBruijnOddPacking.step (cyc j2).σ (π j2 t2)) := by
        rw [show (2 * k) * j2.val + 2 * t2 + 1 + 1 = (2 * k) * j2.val + 2 * t2 + 2 by omega,
          show (2 * k) * j2.val + 2 * t2 + 2 + 1 = (2 * k) * j2.val + 2 * t2 + 3 by omega,
          hp2.1, hp2.2, ← hπ_step j2 t2]; ring
      rw [hl, hr] at hsum
      have b1 := hS_bounds _ (hmem_step j1 (π j1 t1))
      have b2 := hS_neg_bounds _ (hmem_step j2 (π j2 t2))
      have := congrArg Fin.val hsum; omega
    · -- `i1` odd, `i2` even: impossible!
      exfalso
      have hp1 := hw_pair_odd j1 t1 ht1
      have hp2 := hw_pair_even j2 t2 ht2
      have hsum := congrArg (fun p : Fin k × Fin k => p.1 + p.2) heq
      dsimp at hsum
      have hl : (w ((2 * k) * j1.val + 2 * t1 + 1 + 1) - w ((2 * k) * j1.val + 2 * t1 + 1)) +
          (w ((2 * k) * j1.val + 2 * t1 + 1 + 1 + 1) - w ((2 * k) * j1.val + 2 * t1 + 1 + 1)) =
          -(DeBruijnOddPacking.step (cyc j1).σ (π j1 t1)) := by
        rw [show (2 * k) * j1.val + 2 * t1 + 1 + 1 = (2 * k) * j1.val + 2 * t1 + 2 by omega,
          show (2 * k) * j1.val + 2 * t1 + 2 + 1 = (2 * k) * j1.val + 2 * t1 + 3 by omega,
          hp1.1, hp1.2, ← hπ_step j1 t1]; ring
      have hr : (w ((2 * k) * j2.val + 2 * t2 + 1) - w ((2 * k) * j2.val + 2 * t2)) +
          (w ((2 * k) * j2.val + 2 * t2 + 1 + 1) - w ((2 * k) * j2.val + 2 * t2 + 1)) =
          DeBruijnOddPacking.step (cyc j2).σ (π j2 t2) := by
        rw [hp2.1, show (2 * k) * j2.val + 2 * t2 + 1 + 1 = (2 * k) * j2.val + 2 * t2 + 2 by omega,
          hp2.2, ← hπ_step j2 t2]; ring
      rw [hl, hr] at hsum
      have b1 := hS_neg_bounds _ (hmem_step j1 (π j1 t1))
      have b2 := hS_bounds _ (hmem_step j2 (π j2 t2))
      have := congrArg Fin.val hsum; omega
    · -- Both odd!
      have hp1 := hw_pair_odd j1 t1 ht1
      have hp2 := hw_pair_odd j2 t2 ht2
      have h1 : π j1 (t1 + 1) + π j1 t1 = π j2 (t2 + 1) + π j2 t2 := by
        have := congrArg Prod.fst heq; dsimp at this
        rw [show (2 * k) * j1.val + 2 * t1 + 1 + 1 = (2 * k) * j1.val + 2 * t1 + 2 by omega,
            show (2 * k) * j2.val + 2 * t2 + 1 + 1 = (2 * k) * j2.val + 2 * t2 + 2 by omega,
            hp1.1, hp2.1] at this
        exact this
      have h2' : -(2 : Fin k) * π j1 (t1 + 1) = -(2 : Fin k) * π j2 (t2 + 1) := by
        have := congrArg Prod.snd heq; dsimp at this
        rw [show (2 * k) * j1.val + 2 * t1 + 1 + 1 = (2 * k) * j1.val + 2 * t1 + 2 by omega,
            show (2 * k) * j1.val + 2 * t1 + 2 + 1 = (2 * k) * j1.val + 2 * t1 + 3 by omega,
            show (2 * k) * j2.val + 2 * t2 + 1 + 1 = (2 * k) * j2.val + 2 * t2 + 2 by omega,
            show (2 * k) * j2.val + 2 * t2 + 2 + 1 = (2 * k) * j2.val + 2 * t2 + 3 by omega,
            hp1.2, hp2.2] at this
        exact this
      have hnext_eq : π j1 (t1 + 1) = π j2 (t2 + 1) := h2_cancel _ _ h2'
      have hx_eq : π j1 t1 = π j2 t2 := by linear_combination h1 - hnext_eq
      have hst_eq : DeBruijnOddPacking.step (cyc j1).σ (π j1 t1) = DeBruijnOddPacking.step (cyc j2).σ (π j1 t1) := by
        rw [← hπ_step j1 t1, hx_eq, ← hπ_step j2 t2, hnext_eq]
      have hj_eq : j1 = j2 := hstep_inj (π j1 t1) hst_eq
      subst hj_eq
      have ht_eq : (⟨t1, ht1⟩ : Fin k) = ⟨t2, ht2⟩ := (cyc j1).orbit_bijective.1 hx_eq
      have : t1 = t2 := congrArg Fin.val ht_eq
      subst this; rfl
  · -- Sum avoidance: `d i + d (i + 1) ∉ {0, 1, -1, 2, -2, 3, -3}`!
    have hnot_forb : ∀ s : Fin k, 4 ≤ s.val → s.val ≤ k - 4 →
        s ∉ ({0, 1, -1, 2, -2, 3, -3} : Finset (Fin k)) := by
      intro s hlo hhi hmem
      have hv0 : (0 : Fin k).val = 0 := Fin.val_zero k
      have hv1 : (1 : Fin k).val = 1 := by
        change ((1 : ℕ) : Fin k).val = 1; simp [Nat.mod_eq_of_lt (by omega : 1 < k)]
      have hv2 : (2 : Fin k).val = 2 := by
        change ((2 : ℕ) : Fin k).val = 2; simp [Nat.mod_eq_of_lt (by omega : 2 < k)]
      have hv3 : (3 : Fin k).val = 3 := by
        change ((3 : ℕ) : Fin k).val = 3; simp [Nat.mod_eq_of_lt (by omega : 3 < k)]
      have hvn1 : (-(1 : Fin k)).val = k - 1 := by
        rw [DeBruijnOddPacking.fin_val_neg_of_ne_zero 1 (by omega), hv1]
      have hvn2 : (-(2 : Fin k)).val = k - 2 := by
        rw [DeBruijnOddPacking.fin_val_neg_of_ne_zero 2 (by omega), hv2]
      have hvn3 : (-(3 : Fin k)).val = k - 3 := by
        rw [DeBruijnOddPacking.fin_val_neg_of_ne_zero 3 (by omega), hv3]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    intro i hi
    obtain ⟨j, t, ht, rfl | rfl⟩ := hdecomp_idx i hi
    · have hp := hw_pair_even j t ht
      have hsum : (w ((2 * k) * j.val + 2 * t + 1) - w ((2 * k) * j.val + 2 * t)) +
          (w ((2 * k) * j.val + 2 * t + 1 + 1) - w ((2 * k) * j.val + 2 * t + 1)) =
          DeBruijnOddPacking.step (cyc j).σ (π j t) := by
        rw [hp.1, show (2 * k) * j.val + 2 * t + 1 + 1 = (2 * k) * j.val + 2 * t + 2 by omega,
          hp.2, ← hπ_step j t]; ring
      rw [hsum]
      have hs : DeBruijnOddPacking.step (cyc j).σ (π j t) ∈ DeBruijnOddPacking.S_set k := by
        rw [← hstep_img (π j t)]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      have ⟨b1, b2⟩ := hS_bounds _ hs
      exact hnot_forb _ b1 (by omega)
    · have hp := hw_pair_odd j t ht
      have hsum : (w ((2 * k) * j.val + 2 * t + 1 + 1) - w ((2 * k) * j.val + 2 * t + 1)) +
          (w ((2 * k) * j.val + 2 * t + 1 + 1 + 1) - w ((2 * k) * j.val + 2 * t + 1 + 1)) =
          -(DeBruijnOddPacking.step (cyc j).σ (π j t)) := by
        rw [show (2 * k) * j.val + 2 * t + 1 + 1 = (2 * k) * j.val + 2 * t + 2 by omega,
          show (2 * k) * j.val + 2 * t + 2 + 1 = (2 * k) * j.val + 2 * t + 3 by omega,
          hp.1, hp.2, ← hπ_step j t]; ring
      rw [hsum]
      have hs : DeBruijnOddPacking.step (cyc j).σ (π j t) ∈ DeBruijnOddPacking.S_set k := by
        rw [← hstep_img (π j t)]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      have ⟨b1, b2⟩ := hS_neg_bounds _ hs
      exact hnot_forb _ (by omega) b2
  · -- Block shape: `w o = 0`, `w (o + 1) = 0`, `c (o + k + 1) a = c o a + 1` (`a ≠ 0`), `c (o + 2*k) a = c o a + 2`!
    intro j hj
    let jf : Fin m := ⟨j, hj⟩
    let o := (2 * k) * j
    refine ⟨(hw_block_zero j hj).1, (hw_block_zero j hj).2, ?_, ?_⟩
    · -- Half block `o + k + 1`: every `a ≠ 0` occurs exactly once in `w (o + r)` for `r < k + 1`!
      intro a ha
      dsimp only
      rw [show o + k + 1 = o + (k + 1) by omega, count_range_add]
      congr 1
      have hlen : ((List.range (k + 1)).filter fun r => w (o + r) == a).length = 1 := by
        -- Convert list filter length to `Finset.card` on `Fin (k + 1)`!
        have hfin : ((List.range (k + 1)).filter fun r => w (o + r) == a).length =
            ((Finset.range (k + 1)).filter fun r => w (o + r) = a).card := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
          congr 1; ext r; simp
        rw [hfin, Finset.card_eq_one]
        obtain ⟨u, hu⟩ := (cyc jf).ham a
        have hu_pos : 0 < u.val := by
          by_contra h0; have hu0 : u.val = 0 := by omega
          rw [hu0] at hu; exact ha hu.symm
        let half := (k - 1) / 2
        have hkh : k = 2 * half + 1 := by omega
        by_cases hule : u.val ≤ half
        · refine ⟨2 * u.val, ?_⟩
          ext r
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hr, hwa⟩
            have ht : r / 2 < k := by omega
            have hhalf_r : r / 2 ≤ half := by omega
            by_cases hpar : r % 2 = 0
            · have hwr : w (o + r) = π jf (r / 2) := by
                have := (hw_block jf (r / 2) ht).1
                rwa [show (2 * k) * jf.val + 2 * (r / 2) = o + r by dsimp [o, jf]; omega] at this
              rw [hwr] at hwa
              have heq := (cyc jf).orbit_bijective.1 (a₁ := ⟨r / 2, ht⟩) (a₂ := u) (hwa.trans hu.symm)
              have hval := congrArg Fin.val heq; dsimp at hval; omega
            · have hwr : w (o + r) = -(π jf (r / 2)) := by
                have := (hw_block jf (r / 2) ht).2
                rwa [show (2 * k) * jf.val + 2 * (r / 2) + 1 = o + r by dsimp [o, jf]; omega] at this
              rw [hwr, ← (cyc jf).orbit_antipal (r / 2) (by omega)] at hwa
              by_cases hr0 : r / 2 = 0
              · rw [hr0, Nat.sub_zero, (cyc jf).orbit_period] at hwa; exact False.elim (ha hwa.symm)
              · have hlt : k - r / 2 < k := by omega
                have heq := (cyc jf).orbit_bijective.1 (a₁ := ⟨k - r / 2, hlt⟩) (a₂ := u) (hwa.trans hu.symm)
                have hval := congrArg Fin.val heq; dsimp at hval; omega
          · rintro rfl
            refine ⟨by omega, ?_⟩
            have h1 := (hw_block jf u.val u.isLt).1
            exact h1.trans hu
        · refine ⟨2 * (k - u.val) + 1, ?_⟩
          ext r
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hr, hwa⟩
            have ht : r / 2 < k := by omega
            have hhalf_r : r / 2 ≤ half := by omega
            by_cases hpar : r % 2 = 0
            · have hwr : w (o + r) = π jf (r / 2) := by
                have := (hw_block jf (r / 2) ht).1
                rwa [show (2 * k) * jf.val + 2 * (r / 2) = o + r by dsimp [o, jf]; omega] at this
              rw [hwr] at hwa
              have heq := (cyc jf).orbit_bijective.1 (a₁ := ⟨r / 2, ht⟩) (a₂ := u) (hwa.trans hu.symm)
              have hval := congrArg Fin.val heq; dsimp at hval; omega
            · have hwr : w (o + r) = -(π jf (r / 2)) := by
                have := (hw_block jf (r / 2) ht).2
                rwa [show (2 * k) * jf.val + 2 * (r / 2) + 1 = o + r by dsimp [o, jf]; omega] at this
              rw [hwr, ← (cyc jf).orbit_antipal (r / 2) (by omega)] at hwa
              by_cases hr0 : r / 2 = 0
              · rw [hr0, Nat.sub_zero, (cyc jf).orbit_period] at hwa; exact False.elim (ha hwa.symm)
              · have hlt : k - r / 2 < k := by omega
                have heq := (cyc jf).orbit_bijective.1 (a₁ := ⟨k - r / 2, hlt⟩) (a₂ := u) (hwa.trans hu.symm)
                have hval := congrArg Fin.val heq; dsimp at hval; omega
          · rintro rfl
            refine ⟨by omega, ?_⟩
            have hku : k - u.val < k := by omega
            have h1 := (hw_block jf (k - u.val) hku).2
            have hanti := (cyc jf).orbit_antipal u.val (le_of_lt u.isLt)
            change π jf (k - u.val) = -(π jf u.val) at hanti
            rw [hanti, neg_neg] at h1
            exact h1.trans hu
      exact_mod_cast hlen
    · -- Full block `o + 2 * k`: every `a` occurs exactly twice in `w (o + r)` for `r < 2 * k`!
      intro a
      dsimp only
      rw [count_range_add]
      congr 1
      have hlen : ((List.range (2 * k)).filter fun r => w (o + r) == a).length = 2 := by
        have hfin : ((List.range (2 * k)).filter fun r => w (o + r) == a).length =
            ((Finset.range (2 * k)).filter fun r => w (o + r) = a).card := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
          congr 1; ext r; simp
        rw [hfin]
        obtain ⟨u, hu⟩ := (cyc jf).ham a
        obtain ⟨v, hv⟩ := (cyc jf).ham (-a)
        have hset : (Finset.range (2 * k)).filter (fun r => w (o + r) = a) = {2 * u.val, 2 * v.val + 1} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hr, hwa⟩
            have ht : r / 2 < k := by omega
            by_cases hpar : r % 2 = 0
            · left
              have hwr : w (o + r) = π jf (r / 2) := by
                have := (hw_block jf (r / 2) ht).1
                rwa [show (2 * k) * jf.val + 2 * (r / 2) = o + r by dsimp [o, jf]; omega] at this
              rw [hwr] at hwa
              have heq := (cyc jf).orbit_bijective.1 (a₁ := ⟨r / 2, ht⟩) (a₂ := u) (hwa.trans hu.symm)
              have hval := congrArg Fin.val heq; dsimp at hval; omega
            · right
              have hwr : w (o + r) = -(π jf (r / 2)) := by
                have := (hw_block jf (r / 2) ht).2
                rwa [show (2 * k) * jf.val + 2 * (r / 2) + 1 = o + r by dsimp [o, jf]; omega] at this
              rw [hwr] at hwa
              have hneg : π jf (r / 2) = -a := by linear_combination -hwa
              have heq := (cyc jf).orbit_bijective.1 (a₁ := ⟨r / 2, ht⟩) (a₂ := v) (hneg.trans hv.symm)
              have hval := congrArg Fin.val heq; dsimp at hval; omega
          · rintro (rfl | rfl)
            · refine ⟨by omega, ?_⟩
              have h1 := (hw_block jf u.val u.isLt).1
              exact h1.trans hu
            · refine ⟨by omega, ?_⟩
              have h1 := (hw_block jf v.val v.isLt).2
              rw [show o + (2 * v.val + 1) = (2 * k) * jf.val + 2 * v.val + 1 by dsimp [o, jf]; omega, h1]
              dsimp only [π]
              rw [hv, neg_neg]
        rw [hset, Finset.card_pair (by omega)]
      exact_mod_cast hlen
