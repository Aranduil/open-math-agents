import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R2_H4_R1

open scoped Fin.CommRing

namespace DeBruijnEvenPacking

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

private lemma mod_eq_zero_of_add_mod_eq {a b n : ℕ} (hn : 0 < n)
    (h : (a + b) % n = b % n) : a % n = 0 := by
  rw [Nat.add_mod] at h
  have ha := Nat.mod_lt a hn; have hb := Nat.mod_lt b hn
  by_cases hlt : a % n + b % n < n
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hsub : (a % n + b % n) % n = a % n + b % n - n := by
      have h1 : a % n + b % n = n + (a % n + b % n - n) := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at h; omega

private lemma mod_eq_of_add_mod_eq {a b c n : ℕ} (hn : 0 < n)
    (h : (a % n + c % n) % n = (b % n + c % n) % n) : a % n = b % n := by
  have ha := Nat.mod_lt a hn; have hb := Nat.mod_lt b hn; have hc := Nat.mod_lt c hn
  have hred : ∀ x : ℕ, x < n → (x + c % n) % n = if x + c % n < n then x + c % n else x + c % n - n := by
    intro x hx; split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have h1 : x + c % n = n + (x + c % n - n) := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hred _ ha, hred _ hb] at h
  split_ifs at h <;> omega

private lemma mod_neg_eq {a b n : ℕ} (hb1 : 0 < b) (hb2 : b < n)
    (h : (a + b) % n = 0) : a % n = n - b := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt hb2] at h
  have ha := Nat.mod_lt a (by omega : 0 < n)
  by_cases hlt : a % n + b < n
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hsub : (a % n + b) % n = a % n + b - n := by
      have h1 : a % n + b = n + (a % n + b - n) := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at h; omega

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
private lemma stepDecomp_S_set_cop6 : ∀ (k : ℕ) [NeZero k],
    11 ≤ k → ¬(2 ∣ k) → ¬(3 ∣ k) →
    StepDecomp k (S_set k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro _ hk h2 h3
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
      have hp_ge5 : 5 ≤ p := by
        by_contra hlt; push Not at hlt
        have hp2 : 2 ≤ p := hp.two_le
        interval_cases p
        · exact h2 hp_dvd
        · exact h3 hp_dvd
        · exact (by decide : ¬Nat.Prime 4) hp
      have hp_odd : p % 2 = 1 := by
        have := hp.eq_two_or_odd; omega
      have hq_ge_p : p ≤ q := by
        have hsq : p ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hprime
        nlinarith
      have hq_lt_k : q < k := by nlinarith
      have hq_dvd : q ∣ k := ⟨p, by rw [hk_eq, mul_comm]⟩
      have hq2 : ¬(2 ∣ q) := fun hd => h2 (dvd_trans hd hq_dvd)
      have hq3 : ¬(3 ∣ q) := fun hd => h3 (dvd_trans hd hq_dvd)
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
      letI : NeZero q := ⟨by omega⟩
      letI : NeZero (p * q) := ⟨by omega⟩
      suffices hmain : StepDecomp (p * q) (S_set (p * q)) by
        have hcast : ∀ {n m : ℕ} [NeZero n] [NeZero m], n = m → StepDecomp m (S_set m) → StepDecomp n (S_set n) := by
          intro n m _ _ hnm; subst hnm; exact id
        exact hcast hk_eq hmain
      by_cases hq_lt11 : q < 11
      · -- Finite base composites: `5 ≤ p ≤ q < 11`, `q` odd, `¬3∣q` -> `(p, q) ∈ {(5, 5), (5, 7), (7, 7)}`!
        have hp_lt11 : p < 11 := by omega
        have hp_cases : p = 5 ∨ p = 7 := by
          by_contra hne
          have h9 : p = 9 := by omega
          exact (by decide : ¬Nat.Prime 9) (h9 ▸ hp)
        have hq_cases : q = 5 ∨ q = 7 := by
          have : q ≠ 9 := fun h9 => hq3 (by omega)
          omega
        have hpq_cases : p * q = 5 * 5 ∨ p * q = 5 * 7 ∨ p * q = 7 * 7 := by
          rcases hp_cases with h5 | h7 <;> rcases hq_cases with hq5 | hq7
          · left; rw [h5, hq5]
          · right; left; rw [h5, hq7]
          · omega
          · right; right; rw [h7, hq7]
        have hcast2 : ∀ {n m : ℕ} [NeZero n] [NeZero m], n = m → StepDecomp m (S_set m) → StepDecomp n (S_set n) := by
          intro n m _ _ hnm; subst hnm; exact id
        have hdecomp_units_n : ∀ (n : ℕ) [NeZero n] (T : Finset (Fin n)),
            (∀ s ∈ T, Nat.Coprime s.val n) → StepDecomp n T := by
          intro n _ T
          induction T using Finset.induction_on with
          | empty => intro _; exact StepDecomp.empty n
          | insert a s ha ihT =>
            intro hcop
            rw [← Finset.union_singleton, Finset.union_comm]
            exact StepDecomp.union (Finset.disjoint_singleton_left.mpr ha)
              (StepDecomp.singleton a (hcop a (Finset.mem_insert_self a s)))
              (ihT fun b hb => hcop b (Finset.mem_insert_of_mem hb))
        rcases hpq_cases with h25 | h35 | h49
        · refine hcast2 h25 ?_
          have ht1 : StepDecomp (5 * 5) ({(5 : Fin (5 * 5)), 4, 9} : Finset (Fin (5 * 5))) :=
            StepDecomp.triple_3step (by decide) (by decide) (by decide) (by decide) (by decide)
              1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
              1 (by decide) (by decide) 4 9 (by decide) (by decide)
              (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr ⟨by decide, by decide⟩) (by decide)
          have ht2 : StepDecomp (5 * 5) ({(10 : Fin (5 * 5)), 6, 11} : Finset (Fin (5 * 5))) :=
            StepDecomp.triple_3step (by decide) (by decide) (by decide) (by decide) (by decide)
              2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
              1 (by decide) (by decide) 6 11 (by decide) (by decide)
              (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl ⟨by decide, by decide⟩) (by decide)
          have hu : StepDecomp (5 * 5) ({(7 : Fin (5 * 5)), 8, 12} : Finset (Fin (5 * 5))) :=
            hdecomp_units_n (5 * 5) _ (by decide)
          have heq : S_set (5 * 5) = (({(5 : Fin (5 * 5)), 4, 9} ∪ {10, 6, 11}) ∪ {7, 8, 12}) := by decide
          rw [heq]
          exact StepDecomp.union (by decide) (StepDecomp.union (by decide) ht1 ht2) hu
        · refine hcast2 h35 ?_
          have hp1 : StepDecomp (5 * 7) ({(5 : Fin (5 * 7)), 12} : Finset (Fin (5 * 7))) :=
            StepDecomp.pair_2step (by decide) (by decide) (by decide) (by decide) 5 12
              (by decide) (by decide) (by decide) (by decide) (by decide)
          have hp2 : StepDecomp (5 * 7) ({(10 : Fin (5 * 7)), 17} : Finset (Fin (5 * 7))) :=
            StepDecomp.pair_2step (by decide) (by decide) (by decide) (by decide) 10 17
              (by decide) (by decide) (by decide) (by decide) (by decide)
          have hp3 : StepDecomp (5 * 7) ({(15 : Fin (5 * 7)), 8} : Finset (Fin (5 * 7))) :=
            StepDecomp.pair_2step (by decide) (by decide) (by decide) (by decide) 15 8
              (by decide) (by decide) (by decide) (by decide) (by decide)
          have ht1 : StepDecomp (5 * 7) ({(7 : Fin (5 * 7)), 6, 13} : Finset (Fin (5 * 7))) :=
            StepDecomp.triple_3step (by decide) (by decide) (by decide) (by decide) (by decide)
              1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
              1 (by decide) (by decide) 6 13 (by decide) (by decide)
              (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr ⟨by decide, by decide⟩) (by decide)
          have ht2 : StepDecomp (5 * 7) ({(14 : Fin (5 * 7)), 4, 11} : Finset (Fin (5 * 7))) :=
            StepDecomp.triple_3step (by decide) (by decide) (by decide) (by decide) (by decide)
              2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
              3 (by decide) (by decide) 4 11 (by decide) (by decide)
              (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr ⟨by decide, by decide⟩) (by decide)
          have hu : StepDecomp (5 * 7) ({(9 : Fin (5 * 7)), 16} : Finset (Fin (5 * 7))) :=
            hdecomp_units_n (5 * 7) _ (by decide)
          have heq : S_set (5 * 7) =
              ((((({(5 : Fin (5 * 7)), 12} ∪ {10, 17}) ∪ {15, 8}) ∪ {7, 6, 13}) ∪ {14, 4, 11}) ∪ {9, 16}) := by decide
          rw [heq]
          exact StepDecomp.union (by decide)
            (StepDecomp.union (by decide)
              (StepDecomp.union (by decide)
                (StepDecomp.union (by decide)
                  (StepDecomp.union (by decide) hp1 hp2) hp3) ht1) ht2) hu
        · refine hcast2 h49 ?_
          have ht1 : StepDecomp (7 * 7) ({(7 : Fin (7 * 7)), 4, 11} : Finset (Fin (7 * 7))) :=
            StepDecomp.triple_3step (by decide) (by decide) (by decide) (by decide) (by decide)
              1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
              3 (by decide) (by decide) 4 11 (by decide) (by decide)
              (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr ⟨by decide, by decide⟩) (by decide)
          have ht2 : StepDecomp (7 * 7) ({(14 : Fin (7 * 7)), 5, 12} : Finset (Fin (7 * 7))) :=
            StepDecomp.triple_3step (by decide) (by decide) (by decide) (by decide) (by decide)
              2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
              2 (by decide) (by decide) 5 12 (by decide) (by decide)
              (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr ⟨by decide, by decide⟩) (by decide)
          have ht3 : StepDecomp (7 * 7) ({(21 : Fin (7 * 7)), 6, 13} : Finset (Fin (7 * 7))) :=
            StepDecomp.triple_3step (by decide) (by decide) (by decide) (by decide) (by decide)
              3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
              1 (by decide) (by decide) 6 13 (by decide) (by decide)
              (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr ⟨by decide, by decide⟩) (by decide)
          let U49 : Finset (Fin (7 * 7)) := {8, 9, 10, 15, 16, 17, 18, 19, 20, 22, 23, 24}
          have hu : StepDecomp (7 * 7) U49 := hdecomp_units_n (7 * 7) U49 (by decide)
          have heq : S_set (7 * 7) =
              ((({(7 : Fin (7 * 7)), 4, 11} ∪ {14, 5, 12}) ∪ {21, 6, 13}) ∪ U49) := by decide
          rw [heq]
          exact StepDecomp.union (by decide)
            (StepDecomp.union (by decide)
              (StepDecomp.union (by decide) ht1 ht2) ht3) hu
      have hq_ge11 : 11 ≤ q := by omega
      have hSq : StepDecomp q (S_set q) := ih q hq_lt_k hq_ge11 hq2 hq3
      let h := (p - 1) / 2
      have hh2 : 2 ≤ h := by omega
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
            rcases hp.dvd_mul.mp h2rn with hp2 | hpr
            · have := Nat.le_of_dvd (by omega) hp2; omega
            · have := Nat.le_of_dvd (by omega) hpr; omega
          · have h2r : (p : ℤ) ∣ 2 * (colR u.1 : ℤ) := (dvd_sub_right (dvd_mul_of_dvd_left hpqZ _)).mp h1
            have h2rn : p ∣ 2 * colR u.1 := Int.ofNat_dvd.mp (by exact_mod_cast h2r)
            rcases hp.dvd_mul.mp h2rn with hp2 | hpr
            · have := Nat.le_of_dvd (by omega) hp2; omega
            · have := Nat.le_of_dvd (by omega) hpr; omega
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
        -- For each `rIdx ∈ {0, 1}`, at least one of columns `2*rIdx` (+r) or `2*rIdx+1` (-r) has `¬hasBad`!
        let goodCol (rIdx : Fin 2) : Fin 6 :=
          if hasBad ⟨2 * rIdx.val, by omega⟩ then ⟨2 * rIdx.val + 1, by omega⟩ else ⟨2 * rIdx.val, by omega⟩
        have hgood_nb : ∀ rIdx : Fin 2, ¬hasBad (goodCol rIdx) := by
          intro rIdx; dsimp [goodCol]
          split_ifs with hb
          · intro hb2
            obtain ⟨a1, ha1, hd1⟩ := hb
            obtain ⟨a2, ha2, hd2⟩ := hb2
            exact hbad_opposite ⟨rIdx.val, by omega⟩ a1 a2 (Finset.mem_Icc.mp ha1).1 (Finset.mem_Icc.mp ha1).2
              (Finset.mem_Icc.mp ha2).1 (Finset.mem_Icc.mp ha2).2 hd1 hd2
          · exact hb
        have hgood_R : ∀ rIdx : Fin 2, colR (goodCol rIdx) = rIdx.val + 1 := by
          intro rIdx; have := rIdx.isLt; dsimp [goodCol, colR]; split_ifs <;> simp <;> omega
        have hgood_pair : ∀ rIdx : Fin 2, (goodCol rIdx, 0) ∈ P ∧
            pairA (goodCol rIdx, 0) = 1 ∧ pairB (goodCol rIdx, 0) = 2 := by
          intro rIdx
          set c := goodCol rIdx
          have hnb : ¬hasBad c := hgood_nb rIdx
          have hrem_eq : remCol c = Finset.Icc 1 h := by
            dsimp [remCol, badPairIdx]; rw [dif_neg hnb]; simp
          have hcard_c : (remCol c).card = h := by rw [hremCol_card, if_neg hnb]
          have hmemP : (c, 0) ∈ P := by
            simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
            exact ⟨c, 0, by dsimp [numPairs]; rw [hcard_c]; omega, rfl⟩
          have hlen : 1 < (remList c).length := by rw [hremList_len, hcard_c]; omega
          have hA_eq : pairA (c, 0) = (remList c)[0] := by
            dsimp [pairA]; exact List.getD_eq_getElem _ _ (by omega)
          have hB_eq : pairB (c, 0) = (remList c)[1] := by
            dsimp [pairB]; exact List.getD_eq_getElem _ _ hlen
          have hmem0 : (remList c)[0] ∈ Finset.Icc 1 h := by
            rw [← hrem_eq, ← hremList_mem]; exact List.getElem_mem (by omega)
          have h1_mem : 1 ∈ remList c := by rw [hremList_mem, hrem_eq, Finset.mem_Icc]; omega
          obtain ⟨i1, hi1_lt, hi1_eq⟩ := List.getElem_of_mem h1_mem
          have h0_le1 : (remList c)[0] ≤ 1 := by
            rcases Nat.eq_zero_or_pos i1 with h0 | hpos
            · subst h0; omega
            · exact le_of_lt (hi1_eq ▸ hremList_lt c 0 i1 (by omega) hi1_lt hpos)
          have hv0 : (remList c)[0] = 1 := by have := Finset.mem_Icc.mp hmem0; omega
          have h2_mem : 2 ∈ remList c := by rw [hremList_mem, hrem_eq, Finset.mem_Icc]; omega
          obtain ⟨i2, hi2_lt, hi2_eq⟩ := List.getElem_of_mem h2_mem
          have hi2_ge1 : 1 ≤ i2 := by
            by_contra hlt; have hi20 : i2 = 0 := by omega
            subst hi20; omega
          have h1_le2 : (remList c)[1] ≤ 2 := by
            rcases eq_or_lt_of_le hi2_ge1 with h1 | hgt
            · subst h1; omega
            · exact le_of_lt (hi2_eq ▸ hremList_lt c 1 i2 hlen hi2_lt hgt)
          have h0_lt1 : (remList c)[0] < (remList c)[1] := hremList_lt c 0 1 (by omega) hlen (by omega)
          have hv1 : (remList c)[1] = 2 := by omega
          exact ⟨hmemP, by rw [hA_eq, hv0], by rw [hB_eq, hv1]⟩
        obtain ⟨hP0, hA0, hB0⟩ := hgood_pair 0
        obtain ⟨hP1, hA1, hB1⟩ := hgood_pair 1
        by_cases hb0 : bad (goodCol 0, 0) j
        · refine ⟨(goodCol 1, 0), hP1, fun hb1 => ?_⟩
          have hR0 : colR (goodCol 0) = 1 := hgood_R 0
          have hR1 : colR (goodCol 1) = 2 := hgood_R 1
          dsimp [bad] at hb0 hb1
          rw [hA0, hB0, hR0] at hb0
          rw [hA1, hB1, hR1] at hb1
          have hsub := dvd_sub hb1 hb0
          have hp_ndvd2 : ¬((p : ℤ) ∣ 2) := fun hd => by
            have hn : p ∣ 2 := by exact_mod_cast hd
            have := Nat.le_of_dvd (by omega) hn; omega
          have hp_ndvd6 : ¬((p : ℤ) ∣ 6) := fun hd => by
            have hn : p ∣ 2 * 3 := by exact_mod_cast hd
            rcases hp.dvd_mul.mp hn with h1 | h2
            · have := Nat.le_of_dvd (by omega) h1; omega
            · have := Nat.le_of_dvd (by omega) h2; omega
          push_cast at hsub
          split_ifs at hsub <;> ring_nf at hsub
          all_goals first | exact hp_ndvd2 hsub | exact hp_ndvd6 hsub | exact hp_ndvd6 (dvd_neg.mp hsub) | exact hp_ndvd2 (dvd_neg.mp hsub)
        · exact ⟨(goodCol 0, 0), hP0, hb0⟩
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

private def S2_set (M : ℕ) [NeZero M] : Finset (Fin M) :=
  (Finset.Icc 2 ((M - 1) / 2)).image (fun s : ℕ => (s : Fin M))

private lemma S2_set_5 : S2_set 5 = {(2 : Fin 5)} := by decide
private lemma S2_set_7 : S2_set 7 = ({(2 : Fin 7)} ∪ {(3 : Fin 7)}) := by decide

private lemma stepDecomp_S2_set (M : ℕ) [NeZero M] (hM : 5 ≤ M) (hodd : M % 2 = 1) (h3 : ¬(3 ∣ M)) :
    StepDecomp M (S2_set M) := by
  have h2 : ¬(2 ∣ M) := by omega
  have hcop2 : Nat.Coprime ((2 : Fin M).val) M := by
    have hv : (2 : Fin M).val = 2 := by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < M)]
    rw [hv]; exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2
  have hcop3 : Nat.Coprime ((3 : Fin M).val) M := by
    have hv : (3 : Fin M).val = 3 := by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 3 < M)]
    rw [hv]; exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
  by_cases hlt11 : M < 11
  · have hM57 : M = 5 ∨ M = 7 := by
      have : M ≠ 9 := fun h9 => h3 (by omega)
      omega
    rcases hM57 with rfl | rfl
    · rw [S2_set_5]; exact StepDecomp.singleton (2 : Fin 5) hcop2
    · have hdisj23 : Disjoint ({(2 : Fin 7)} : Finset (Fin 7)) {(3 : Fin 7)} := by
        rw [Finset.disjoint_singleton]; intro h; have := congrArg Fin.val h; simp at this
      rw [S2_set_7]
      exact StepDecomp.union hdisj23 (StepDecomp.singleton (2 : Fin 7) hcop2)
        (StepDecomp.singleton (3 : Fin 7) hcop3)
  · have hM11 : 11 ≤ M := by omega
    have hS := stepDecomp_S_set_cop6 M hM11 h2 h3
    have h23 : StepDecomp M ({(2 : Fin M)} ∪ {(3 : Fin M)}) := by
      refine StepDecomp.union ?_ (StepDecomp.singleton (2 : Fin M) hcop2) (StepDecomp.singleton (3 : Fin M) hcop3)
      rw [Finset.disjoint_singleton]
      intro h; have hv := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 2 < M), Nat.mod_eq_of_lt (by omega : 3 < M)] at hv
    have hdisj : Disjoint ({(2 : Fin M)} ∪ {(3 : Fin M)}) (S_set M) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_singleton] at hx1
      simp only [S_set, Finset.mem_image, Finset.mem_Icc] at hx2
      obtain ⟨r, ⟨hr1, hr2⟩, rfl⟩ := hx2
      rcases hx1 with h | h <;> (
        have hv := congrArg Fin.val h
        simp [Nat.mod_eq_of_lt (by omega : r < M), Nat.mod_eq_of_lt (by omega : 2 < M),
              Nat.mod_eq_of_lt (by omega : 3 < M)] at hv
        omega)
    have hunion : ({(2 : Fin M)} ∪ {(3 : Fin M)}) ∪ S_set M = S2_set M := by
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, S_set, S2_set, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ((rfl | rfl) | ⟨r, ⟨hr1, hr2⟩, rfl⟩)
        · exact ⟨2, ⟨by omega, by omega⟩, rfl⟩
        · exact ⟨3, ⟨by omega, by omega⟩, rfl⟩
        · exact ⟨r, ⟨by omega, hr2⟩, rfl⟩
      · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
        by_cases h4 : 4 ≤ r
        · exact Or.inr ⟨r, ⟨h4, hr2⟩, rfl⟩
        · left; have : r = 2 ∨ r = 3 := by omega
          rcases this with rfl | rfl <;> simp
    rw [← hunion]
    exact StepDecomp.union hdisj h23 hS

/-! ### Even-alphabet palindromic walks `EvenWalk` and decompositions `EvenDecomp` -/

private structure EvenWalk (k : ℕ) [NeZero k] where
  X : ℕ → Fin k
  hX0 : X 0 = 0
  hXN : X (k / 2) = ((k / 2 : ℕ) : Fin k)
  hstep_odd : ∀ t < k / 2, (X (t + 1) - X t).val % 2 = 1
  htrans : ∀ t1 < k / 2, ∀ t2 < k / 2, 0 < t1 → 0 < t2 → X t1 + X t2 ≠ 0
  hX_ne0 : ∀ t < k / 2, 0 < t → X t ≠ 0
  hX_neN : ∀ t < k / 2, 0 < t → X t ≠ ((k / 2 : ℕ) : Fin k)
  hX_inj : Set.InjOn X (Set.Iio (k / 2))

private def EvenDecomp (k : ℕ) [NeZero k] (A : Finset (Fin k)) : Prop :=
  ∃ (m : ℕ) (W : Fin m → EvenWalk k),
    2 * m = A.card ∧
    (∀ j : Fin m, ∀ t : Fin (k / 2),
      (W j).X (t.val + 1) - (W j).X t.val ∈ A ∧
      -((W j).X (t.val + 1) - (W j).X t.val) ∈ A) ∧
    Function.Injective (fun p : Fin m × Fin (k / 2) × Bool =>
      if p.2.2 then
        (((W p.1).X (p.2.1.val + 1)).val % (k / 2), -((W p.1).X (p.2.1.val + 1) - (W p.1).X p.2.1.val))
      else
        (((W p.1).X p.2.1.val).val % (k / 2), (W p.1).X (p.2.1.val + 1) - (W p.1).X p.2.1.val))

private lemma EvenDecomp.empty (k : ℕ) [NeZero k] : EvenDecomp k ∅ := by
  refine ⟨0, fun j => Fin.elim0 j, by simp, fun j => Fin.elim0 j, fun p => Fin.elim0 p.1⟩

private lemma EvenDecomp.union {k : ℕ} [NeZero k] {A B : Finset (Fin k)}
    (hdisj : Disjoint A B) (hA : EvenDecomp k A) (hB : EvenDecomp k B) :
    EvenDecomp k (A ∪ B) := by
  obtain ⟨m1, W1, hc1, hmem1, hinj1⟩ := hA
  obtain ⟨m2, W2, hc2, hmem2, hinj2⟩ := hB
  let W : Fin (m1 + m2) → EvenWalk k := fun j =>
    if h : j.val < m1 then W1 ⟨j.val, h⟩ else W2 ⟨j.val - m1, by omega⟩
  refine ⟨m1 + m2, W, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj]; omega
  · intro j t
    dsimp [W]
    split_ifs with hj
    · exact ⟨Finset.mem_union_left B (hmem1 ⟨j.val, hj⟩ t).1,
             Finset.mem_union_left B (hmem1 ⟨j.val, hj⟩ t).2⟩
    · exact ⟨Finset.mem_union_right A (hmem2 ⟨j.val - m1, by omega⟩ t).1,
             Finset.mem_union_right A (hmem2 ⟨j.val - m1, by omega⟩ t).2⟩
  · intro p1 p2 heq
    rcases p1 with ⟨j1, t1, b1⟩; rcases p2 with ⟨j2, t2, b2⟩
    have hstep_mem1 : ∀ j : Fin m1, ∀ t : Fin (k / 2), ∀ b : Bool,
        (if b then -((W1 j).X (t.val + 1) - (W1 j).X t.val) else (W1 j).X (t.val + 1) - (W1 j).X t.val) ∈ A := by
      intro j t b; cases b
      · exact (hmem1 j t).1
      · exact (hmem1 j t).2
    have hstep_mem2 : ∀ j : Fin m2, ∀ t : Fin (k / 2), ∀ b : Bool,
        (if b then -((W2 j).X (t.val + 1) - (W2 j).X t.val) else (W2 j).X (t.val + 1) - (W2 j).X t.val) ∈ B := by
      intro j t b; cases b
      · exact (hmem2 j t).1
      · exact (hmem2 j t).2
    have hsnd := congrArg Prod.snd heq
    dsimp [W] at heq hsnd
    by_cases h1 : j1.val < m1 <;> by_cases h2 : j2.val < m1
    · simp only [dif_pos h1, dif_pos h2] at heq
      have h' : ((⟨j1.val, h1⟩, t1, b1) : Fin m1 × Fin (k / 2) × Bool) = (⟨j2.val, h2⟩, t2, b2) := hinj1 heq
      have hjv : j1.val = j2.val := congrArg (fun p => p.1.val) h'
      have ht : t1 = t2 := congrArg (fun p => p.2.1) h'
      have hb : b1 = b2 := congrArg (fun p => p.2.2) h'
      exact Prod.ext (Fin.ext hjv) (Prod.ext ht hb)
    · exfalso
      simp only [dif_pos h1, dif_neg h2] at hsnd
      have ha := hstep_mem1 ⟨j1.val, h1⟩ t1 b1
      have hb := hstep_mem2 ⟨j2.val - m1, by omega⟩ t2 b2
      have hsnd' : (if b1 then -((W1 ⟨j1.val, h1⟩).X (t1.val + 1) - (W1 ⟨j1.val, h1⟩).X t1.val)
                    else (W1 ⟨j1.val, h1⟩).X (t1.val + 1) - (W1 ⟨j1.val, h1⟩).X t1.val) =
                   (if b2 then -((W2 ⟨j2.val - m1, by omega⟩).X (t2.val + 1) - (W2 ⟨j2.val - m1, by omega⟩).X t2.val)
                    else (W2 ⟨j2.val - m1, by omega⟩).X (t2.val + 1) - (W2 ⟨j2.val - m1, by omega⟩).X t2.val) := by
        cases b1 <;> cases b2 <;> simpa using hsnd
      exact Finset.disjoint_left.mp hdisj ha (hsnd' ▸ hb)
    · exfalso
      simp only [dif_neg h1, dif_pos h2] at hsnd
      have ha := hstep_mem1 ⟨j2.val, h2⟩ t2 b2
      have hb := hstep_mem2 ⟨j1.val - m1, by omega⟩ t1 b1
      have hsnd' : (if b1 then -((W2 ⟨j1.val - m1, by omega⟩).X (t1.val + 1) - (W2 ⟨j1.val - m1, by omega⟩).X t1.val)
                    else (W2 ⟨j1.val - m1, by omega⟩).X (t1.val + 1) - (W2 ⟨j1.val - m1, by omega⟩).X t1.val) =
                   (if b2 then -((W1 ⟨j2.val, h2⟩).X (t2.val + 1) - (W1 ⟨j2.val, h2⟩).X t2.val)
                    else (W1 ⟨j2.val, h2⟩).X (t2.val + 1) - (W1 ⟨j2.val, h2⟩).X t2.val) := by
        cases b1 <;> cases b2 <;> simpa using hsnd
      exact Finset.disjoint_left.mp hdisj ha (hsnd'.symm ▸ hb)
    · simp only [dif_neg h1, dif_neg h2] at heq
      have h' : ((⟨j1.val - m1, by omega⟩, t1, b1) : Fin m2 × Fin (k / 2) × Bool) =
          (⟨j2.val - m1, by omega⟩, t2, b2) := hinj2 heq
      have hjv : j1.val - m1 = j2.val - m1 := congrArg (fun p => p.1.val) h'
      have ht : t1 = t2 := congrArg (fun p => p.2.1) h'
      have hb : b1 = b2 := congrArg (fun p => p.2.2) h'
      have hj : j1 = j2 := Fin.ext (by omega)
      exact Prod.ext hj (Prod.ext ht hb)

private lemma even_neg_ne_self {k : ℕ} [NeZero k] (hk_even : k % 2 = 0) (u : Fin k)
    (hne : u.val ≠ k / 2) (hpos : u.val ≠ 0) : u ≠ -u := by
  intro h
  have hval := congrArg Fin.val h
  rw [fin_val_neg_of_ne_zero u hpos] at hval
  have := u.isLt; omega

private lemma EvenDecomp.unit {k : ℕ} [NeZero k] (hk_even : k % 2 = 0) (hk_ge : 4 ≤ k)
    (u : Fin k) (hcop : Nat.Coprime u.val k) :
    EvenDecomp k ({u, -u} : Finset (Fin k)) := by
  have hu_odd : u.val % 2 = 1 := by
    by_contra h
    have h2u : 2 ∣ u.val := by omega
    have h2k : 2 ∣ k := by omega
    have h2g : 2 ∣ Nat.gcd u.val k := Nat.dvd_gcd h2u h2k
    rw [hcop.gcd_eq_one] at h2g; omega
  set N := k / 2
  have h2N : 2 * N = k := by omega
  have hu_neN : u.val ≠ k / 2 := by
    intro heq
    have hNdvd : N ∣ Nat.gcd u.val k := Nat.dvd_gcd (by rw [heq]) ⟨2, by rw [mul_comm]; exact h2N.symm⟩
    rw [hcop.gcd_eq_one] at hNdvd
    have := Nat.le_of_dvd (by omega) hNdvd; omega
  have hu_ne_neg : u ≠ -u := even_neg_ne_self hk_even u hu_neN (by omega)
  have hcopN : Nat.Coprime u.val N :=
    Nat.Coprime.coprime_dvd_right ⟨2, by rw [mul_comm]; exact h2N.symm⟩ hcop
  have hmul_val : ∀ n : ℕ, ((n : Fin k) * u).val = (n * u.val) % k := fun n => by
    rw [Fin.val_mul, Fin.val_natCast, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  let W0 : EvenWalk k := {
    X := fun t => (t : Fin k) * u
    hX0 := by simp
    hXN := by
      apply Fin.ext
      rw [show k / 2 = N from rfl, hmul_val N, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]
      have heq : N * u.val = k * (u.val / 2) + N := by
        have h2u : 2 * (u.val / 2) + 1 = u.val := by omega
        calc N * u.val = N * (2 * (u.val / 2) + 1) := by rw [h2u]
          _ = (2 * N) * (u.val / 2) + N := by ring
          _ = k * (u.val / 2) + N := by rw [h2N]
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : N < k)]
    hstep_odd := by
      intro t _
      have : ((t + 1 : ℕ) : Fin k) * u - (t : Fin k) * u = u := by push_cast; ring
      rw [this]; exact hu_odd
    htrans := by
      intro t1 ht1 t2 ht2 ht1p ht2p heq
      have hsum : ((t1 + t2 : ℕ) : Fin k) * u = 0 := by
        rw [Nat.cast_add, add_mul]; exact heq
      have hval := congrArg Fin.val hsum
      rw [hmul_val, Fin.val_zero] at hval
      have hdvd2 : k ∣ (t1 + t2) := hcop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hval)
      have := Nat.le_of_dvd (by omega) hdvd2
      omega
    hX_ne0 := by
      intro t ht htp heq
      have hval := congrArg Fin.val heq
      rw [hmul_val, Fin.val_zero] at hval
      have hdvd2 : k ∣ t := hcop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hval)
      have := Nat.le_of_dvd htp hdvd2; omega
    hX_neN := by
      intro t ht htp heq
      have hmul2 : ((2 * t : ℕ) : Fin k) * u = 0 := by
        have h1 : (2 : Fin k) * ((t : Fin k) * u) = (2 : Fin k) * ((N : ℕ) : Fin k) := congrArg ((2 : Fin k) * ·) heq
        have h2 : (2 : Fin k) * ((N : ℕ) : Fin k) = 0 := by
          apply Fin.ext
          rw [Fin.val_mul, Fin.val_natCast, Fin.val_zero, show (2 : Fin k).val = 2 by simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < k)],
              Nat.mod_eq_of_lt (by omega : N < k), h2N, Nat.mod_self]
        rw [h2] at h1
        rw [Nat.cast_mul, mul_assoc]; simpa using h1
      have hval := congrArg Fin.val hmul2
      rw [hmul_val, Fin.val_zero] at hval
      have hdvd2 : k ∣ 2 * t := hcop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hval)
      have := Nat.le_of_dvd (by omega) hdvd2; omega
    hX_inj := by
      intro t1 ht1 t2 ht2 heq
      change t1 < N at ht1; change t2 < N at ht2
      change (t1 : Fin k) * u = (t2 : Fin k) * u at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : (((t2 - t1 : ℕ) : Fin k) * u) = 0 := by
          rw [Nat.cast_sub (le_of_lt hlt), sub_mul, heq, sub_self]
        have hval := congrArg Fin.val hdiff
        rw [hmul_val, Fin.val_zero] at hval
        have := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hval)); omega
      · have hdiff : (((t1 - t2 : ℕ) : Fin k) * u) = 0 := by
          rw [Nat.cast_sub (le_of_lt hgt), sub_mul, heq, sub_self]
        have hval := congrArg Fin.val hdiff
        rw [hmul_val, Fin.val_zero] at hval
        have := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hval)); omega
  }
  refine ⟨1, fun _ => W0, by rw [Finset.card_pair hu_ne_neg], ?_, ?_⟩
  · intro _ t
    have hstep : W0.X (t.val + 1) - W0.X t.val = u := by dsimp [W0]; push_cast; ring
    rw [hstep]; simp
  · intro p1 p2 heq
    rcases p1 with ⟨j1, t1, b1⟩; rcases p2 with ⟨j2, t2, b2⟩
    have hj : j1 = j2 := Subsingleton.elim j1 j2; subst hj
    have hstep : ∀ t : ℕ, W0.X (t + 1) - W0.X t = u := fun t => by dsimp [W0]; push_cast; ring
    have hsnd := congrArg Prod.snd heq
    have hfst := congrArg Prod.fst heq
    dsimp only at hsnd hfst
    have hb : b1 = b2 := by
      cases b1 <;> cases b2
      · rfl
      · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, hstep] at hsnd; exact hu_ne_neg hsnd
      · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, hstep] at hsnd; exact hu_ne_neg hsnd.symm
      · rfl
    subst hb
    have hmul_modN : ∀ t : ℕ, ((W0.X t).val) % N = (t * u.val) % N := by
      intro t
      have hv : (W0.X t).val = (t * u.val) % k := hmul_val t
      rw [hv, Nat.mod_mod_of_dvd _ ⟨2, by rw [mul_comm]; exact h2N.symm⟩]
    have ht_eq : t1 = t2 := by
      apply Fin.ext
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte] at hfst
        change (W0.X t1.val).val % N = (W0.X t2.val).val % N at hfst
        rw [hmul_modN, hmul_modN] at hfst
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdvd : N ∣ (t2.val - t1.val) * u.val := by
            have h2 : (t2.val - t1.val) * u.val + t1.val * u.val = t2.val * u.val := by zify [le_of_lt hlt]; ring
            exact Nat.dvd_of_mod_eq_zero (mod_eq_zero_of_add_mod_eq (by omega) (by rw [h2, ← hfst]))
          have := Nat.le_of_dvd (by omega) (hcopN.symm.dvd_of_dvd_mul_right hdvd); omega
        · have hdvd : N ∣ (t1.val - t2.val) * u.val := by
            have h2 : (t1.val - t2.val) * u.val + t2.val * u.val = t1.val * u.val := by zify [le_of_lt hgt]; ring
            exact Nat.dvd_of_mod_eq_zero (mod_eq_zero_of_add_mod_eq (by omega) (by rw [h2, hfst]))
          have := Nat.le_of_dvd (by omega) (hcopN.symm.dvd_of_dvd_mul_right hdvd); omega
      · simp only [↓reduceIte] at hfst
        change (W0.X (t1.val + 1)).val % N = (W0.X (t2.val + 1)).val % N at hfst
        rw [hmul_modN, hmul_modN] at hfst
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdvd : N ∣ (t2.val - t1.val) * u.val := by
            have h2 : (t2.val - t1.val) * u.val + (t1.val + 1) * u.val = (t2.val + 1) * u.val := by zify [le_of_lt hlt]; ring
            exact Nat.dvd_of_mod_eq_zero (mod_eq_zero_of_add_mod_eq (by omega) (by rw [h2, ← hfst]))
          have := Nat.le_of_dvd (by omega) (hcopN.symm.dvd_of_dvd_mul_right hdvd); omega
        · have hdvd : N ∣ (t1.val - t2.val) * u.val := by
            have h2 : (t1.val - t2.val) * u.val + (t2.val + 1) * u.val = (t1.val + 1) * u.val := by zify [le_of_lt hgt]; ring
            exact Nat.dvd_of_mod_eq_zero (mod_eq_zero_of_add_mod_eq (by omega) (by rw [h2, hfst]))
          have := Nat.le_of_dvd (by omega) (hcopN.symm.dvd_of_dvd_mul_right hdvd); omega
    subst ht_eq; rfl

/-! ### Universal `2^e`-lift of `StepDecomp M S` to `EvenDecomp (2^e * M)` -/

private def liftOdd {M : ℕ} (s : Fin M) : ℕ :=
  if s.val % 2 = 1 then s.val else s.val + M

private lemma liftOdd_odd {M : ℕ} (hM_odd : M % 2 = 1) (s : Fin M) :
    liftOdd s % 2 = 1 := by
  dsimp [liftOdd]; split_ifs <;> omega

private lemma liftOdd_lt {M : ℕ} (s : Fin M) : liftOdd s < 2 * M := by
  dsimp [liftOdd]; split_ifs <;> omega

private lemma liftOdd_mod {M : ℕ} (s : Fin M) : liftOdd s % M = s.val := by
  dsimp [liftOdd]; split_ifs
  · exact Nat.mod_eq_of_lt s.isLt
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]

set_option maxHeartbeats 800000 in
private lemma EvenDecomp.lift_APCycle {M e : ℕ} [NeZero M] [NeZero (2 ^ e * M)]
    (hM_odd : M % 2 = 1) (hM_ge : 3 ≤ M) (he : 1 ≤ e)
    {S : Finset (Fin M)} (hS_asym : ∀ s ∈ S, -s ∉ S) (hS : StepDecomp M S) :
    let L := 2 ^ (e - 1)
    let liftPos : Finset (Fin (2 ^ e * M)) :=
      (S ×ˢ Finset.range L).image (fun sc : Fin M × ℕ => ((liftOdd sc.1 + 2 * sc.2 * M : ℕ) : Fin (2 ^ e * M)))
    EvenDecomp (2 ^ e * M) (liftPos ∪ liftPos.image (-·)) := by
  intro L liftPos
  let k := 2 ^ e * M
  let N := L * M
  have hpow2 : 2 ^ e = 2 * L := by
    dsimp [L]; conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
  have hk_eq : k = 2 * N := by dsimp [k, N]; rw [hpow2]; ring
  have hk_div2 : k / 2 = N := by rw [hk_eq, Nat.mul_div_cancel_left _ (by omega)]
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (by positivity)
  have hM_pos : 0 < M := by omega
  have hN_pos : 0 < N := Nat.mul_pos hL_pos hM_pos
  have hk_even : k % 2 = 0 := by rw [hk_eq]; omega
  obtain ⟨C, hC_spec⟩ := hS
  have hC_mem : ∀ x j, step (C j).σ x ∈ S := fun x j => by
    rw [← hC_spec x]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hC_inj : ∀ x, Function.Injective (fun j : Fin S.card => step (C j).σ x) := by
    intro x
    have hcard : (Finset.univ.image (fun j : Fin S.card => step (C j).σ x)).card =
        (Finset.univ : Finset (Fin S.card)).card := by
      rw [hC_spec x, Finset.card_univ, Fintype.card_fin]
    have hinjOn := Finset.injOn_of_card_image_eq hcard
    intro j1 j2 heq; exact hinjOn (Finset.mem_univ j1) (Finset.mem_univ j2) heq
  -- Check `liftPos` cardinality and disjointness from `-liftPos`!
  have hembed_lt : ∀ sc : Fin M × ℕ, sc.2 < L → liftOdd sc.1 + 2 * sc.2 * M < k := by
    intro sc hsc
    have h1 := liftOdd_lt sc.1
    have h2 : 2 * sc.2 * M + 2 * M = 2 * (sc.2 + 1) * M := by ring
    have h3 : 2 * (sc.2 + 1) * M ≤ 2 * L * M := by
      have : sc.2 + 1 ≤ L := hsc
      exact Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 this)
    have h4 : 2 * L * M = k := by dsimp [k]; rw [hpow2]
    omega
  have hembed_inj : Set.InjOn (fun sc : Fin M × ℕ => ((liftOdd sc.1 + 2 * sc.2 * M : ℕ) : Fin k))
      (S ×ˢ Finset.range L : Finset (Fin M × ℕ)) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at ha hb
    have hv := congrArg Fin.val heq
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (hembed_lt a ha.2), Nat.mod_eq_of_lt (hembed_lt b hb.2)] at hv
    have hm := congrArg (· % M) hv
    rw [show 2 * a.2 * M = (2 * a.2) * M by ring, show 2 * b.2 * M = (2 * b.2) * M by ring,
        Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, liftOdd_mod, liftOdd_mod] at hm
    have hs : a.1 = b.1 := Fin.ext hm
    have hc : a.2 = b.2 := by rw [hs] at hv; nlinarith
    exact Prod.ext hs hc
  have hliftPos_card : liftPos.card = S.card * L := by
    dsimp [liftPos]
    rw [Finset.card_image_of_injOn hembed_inj, Finset.card_product, Finset.card_range]
  have hliftPos_disj : Disjoint liftPos (liftPos.image (-·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [liftPos, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx1 hx2
    obtain ⟨⟨s1, c1⟩, ⟨hs1, hc1⟩, rfl⟩ := hx1
    obtain ⟨y, ⟨⟨s2, c2⟩, ⟨hs2, hc2⟩, rfl⟩, hy⟩ := hx2
    have hsum0 : (((liftOdd s1 + 2 * c1 * M : ℕ) : Fin k) + ((liftOdd s2 + 2 * c2 * M : ℕ) : Fin k)) = 0 := by
      rw [← hy]; abel
    have hval := congrArg Fin.val hsum0
    have hmod_k : ((liftOdd s1 + 2 * c1 * M) + (liftOdd s2 + 2 * c2 * M)) % k = 0 := by
      simpa [Fin.val_add, Fin.val_natCast, Nat.add_mod] using hval
    have hmod_M : ((liftOdd s1 + 2 * c1 * M) + (liftOdd s2 + 2 * c2 * M)) % M = 0 := by
      have hkM : M ∣ k := ⟨2 ^ e, by dsimp [k]; ring⟩
      have := Nat.mod_mod_of_dvd ((liftOdd s1 + 2 * c1 * M) + (liftOdd s2 + 2 * c2 * M)) hkM
      rw [hmod_k] at this; simpa using this.symm
    have hadd_M : (s1 + s2).val = 0 := by
      rw [Fin.val_add]
      have : ((liftOdd s1 + 2 * c1 * M) + (liftOdd s2 + 2 * c2 * M)) % M = (s1.val + s2.val) % M := by
        rw [Nat.add_mod, show 2 * c1 * M = (2 * c1) * M by ring, show 2 * c2 * M = (2 * c2) * M by ring,
            Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, liftOdd_mod, liftOdd_mod]
      omega
    have hs2_eq : s2 = -s1 := eq_neg_of_add_eq_zero_right (Fin.ext hadd_M)
    exact hS_asym s1 hs1 (hs2_eq ▸ hs2)
  -- Helper: build `EvenWalk k` from `(j : Fin S.card)` and `(c : Fin L)`!
  let π (j : Fin S.card) (t : ℕ) : Fin M := (fun y => -(C j).σ y)^[t] 0
  let stepAt (j : Fin S.card) (c : Fin L) (t : ℕ) : Fin k :=
    ((liftOdd (step (C j).σ (π j (t % M))) + 2 * c.val * M : ℕ) : Fin k)
  let Xwalk (j : Fin S.card) (c : Fin L) (t : ℕ) : Fin k :=
    ∑ i ∈ Finset.range t, stepAt j c i
  have hstepAt_odd : ∀ j c t, (stepAt j c t).val % 2 = 1 := by
    intro j c t
    have hlt := hembed_lt (step (C j).σ (π j (t % M)), c.val) c.isLt
    dsimp only at hlt
    dsimp [stepAt]
    rw [Nat.mod_eq_of_lt hlt, Nat.add_mod, show 2 * c.val * M = 2 * (c.val * M) by ring,
        Nat.mul_mod_right, add_zero, Nat.mod_mod]
    exact liftOdd_odd hM_odd (step (C j).σ (π j (t % M)))
  have hstepAt_mem : ∀ j c t, stepAt j c t ∈ liftPos := by
    intro j c t
    simp only [liftPos, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨step (C j).σ (π j (t % M)), c.val⟩, ⟨hC_mem (π j (t % M)) j, c.isLt⟩, rfl⟩
  have hstepAt_per : ∀ j c t, stepAt j c (t + M) = stepAt j c t := by
    intro j c t; dsimp [stepAt]; rw [Nat.add_mod_right]
  have hstepAt_pal : ∀ j c r, r < M → stepAt j c (M - 1 - r) = stepAt j c r := by
    intro j c r hr
    dsimp [stepAt]
    rw [Nat.mod_eq_of_lt (by omega : M - 1 - r < M), Nat.mod_eq_of_lt hr]
    congr 2
    -- Show `π j (M - 1 - r) = (C j).σ (π j r)` using `APCycle.orbit_antipal`!
    have hap := (C j).orbit_antipal (r + 1) (by omega)
    have h1 : π j (M - 1 - r) = -π j (r + 1) := by
      simpa [π, show M - (r + 1) = M - 1 - r by omega] using hap
    have h2 : π j (r + 1) = -((C j).σ (π j r)) :=
      Function.iterate_succ_apply' (fun y => -(C j).σ y) r 0
    have h3 : π j (M - 1 - r) = (C j).σ (π j r) := by rw [h1, h2, neg_neg]
    rw [h3]
    dsimp [step]; rw [(C j).inv]; ring
  have hX_succ : ∀ j c t, Xwalk j c (t + 1) = Xwalk j c t + stepAt j c t := fun j c t =>
    Finset.sum_range_succ _ t
  have hX_add_M : ∀ j c t, Xwalk j c (t + M) = Xwalk j c t + Xwalk j c M := by
    intro j c t
    induction t with
    | zero => simp [Xwalk]
    | succ t ih =>
      rw [show t + 1 + M = (t + M) + 1 by omega, hX_succ, hX_succ, ih, hstepAt_per]
      abel
  have hX_mul_M : ∀ j c a r, Xwalk j c (a * M + r) = (a : Fin k) * Xwalk j c M + Xwalk j c r := by
    intro j c a r
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show (a + 1) * M + r = (a * M + r) + M by ring, hX_add_M, ih]
      push_cast; ring
  have hX_pal_sum : ∀ j c r, r ≤ M → Xwalk j c r + Xwalk j c (M - r) = Xwalk j c M := by
    intro j c r hr
    induction r with
    | zero => simp [Xwalk]
    | succ r ih =>
      have hr' : r < M := by omega
      have hsub : M - r = (M - (r + 1)) + 1 := by omega
      have h1 := ih (by omega)
      rw [hsub, hX_succ] at h1
      rw [hX_succ, ← hstepAt_pal j c r hr', show M - 1 - r = M - (r + 1) by omega]
      rw [← h1]; abel
  have hX_modM : ∀ j c t, (Xwalk j c t).val % M = (π j (t % M)).val := by
    intro j c t
    induction t with
    | zero => simp [Xwalk, π]
    | succ t ih =>
      rw [hX_succ]
      have hkM : M ∣ k := ⟨2 ^ e, by dsimp [k]; ring⟩
      have hval_add : (Xwalk j c t + stepAt j c t).val % M =
          ((Xwalk j c t).val % M + (stepAt j c t).val % M) % M := by
        rw [Fin.val_add, Nat.mod_mod_of_dvd _ hkM, Nat.add_mod]
      have hstep_modM : (stepAt j c t).val % M = (step (C j).σ (π j (t % M))).val := by
        have hlt := hembed_lt (step (C j).σ (π j (t % M)), c.val) c.isLt
        dsimp [stepAt]
        rw [Nat.mod_eq_of_lt hlt, show 2 * c.val * M = (2 * c.val) * M by ring,
            Nat.add_mul_mod_self_right, liftOdd_mod]
      rw [hval_add, ih, hstep_modM]
      have hpi_succ : π j ((t + 1) % M) = π j (t % M) + step (C j).σ (π j (t % M)) := by
        have hper : ∀ n, π j (n % M) = π j n := by
          intro n
          have := (C j).orbit_period
          conv_rhs => rw [← Nat.div_add_mod n M]
          clear hval_add hstep_modM ih
          induction (n / M) with
          | zero => simp
          | succ q ihq =>
            rw [show M * (q + 1) + n % M = (M * q + n % M) + M by ring]
            dsimp [π] at ihq ⊢
            rw [Function.iterate_add_apply, (C j).orbit_period, ihq]
        rw [hper (t + 1), hper t]
        have hsucc : π j (t + 1) = -((C j).σ (π j t)) :=
          Function.iterate_succ_apply' (fun y => -(C j).σ y) t 0
        rw [hsucc]; dsimp [step]; abel
      rw [hpi_succ, Fin.val_add]
  have hX_mod2 : ∀ j c t, (Xwalk j c t).val % 2 = t % 2 := by
    intro j c t
    induction t with
    | zero => simp [Xwalk]
    | succ t ih =>
      rw [hX_succ, Fin.val_add, Nat.mod_mod_of_dvd _ ⟨N, by rw [hk_eq]⟩, Nat.add_mod, ih, hstepAt_odd]
      omega
  have hDelta_props : ∀ j c, ∃ u : ℕ, (Xwalk j c M).val = u * M ∧ u % 2 = 1 := by
    intro j c
    have hm0 : (Xwalk j c M).val % M = 0 := by
      rw [hX_modM, Nat.mod_self]; simp [π]
    have hm2 : (Xwalk j c M).val % 2 = 1 := by rw [hX_mod2]; exact hM_odd
    refine ⟨(Xwalk j c M).val / M, ?_, ?_⟩
    · rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm0)).symm
    · have heq := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm0))
      have hdiv_odd : ((Xwalk j c M).val / M) % 2 = 1 := by
        by_contra h
        have h0 : (M * ((Xwalk j c M).val / M)) % 2 = 0 := by
          rw [Nat.mul_mod, hM_odd, show ((Xwalk j c M).val / M) % 2 = 0 by omega]
        rw [heq] at h0; omega
      exact hdiv_odd
  have h2pow_cop_odd : ∀ u : ℕ, u % 2 = 1 → ∀ n : ℕ, Nat.Coprime (2 ^ n) u := by
    intro u hu n
    exact (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)))
  -- Construct `W : Fin S.card × Fin L → EvenWalk k`!
  let Wpair (jc : Fin S.card × Fin L) : EvenWalk k := {
    X := Xwalk jc.1 jc.2
    hX0 := by simp [Xwalk]
    hXN := by
      rw [hk_div2]
      obtain ⟨u, hu_eq, hu_odd⟩ := hDelta_props jc.1 jc.2
      have h1 : Xwalk jc.1 jc.2 N = (L : Fin k) * Xwalk jc.1 jc.2 M := by
        dsimp [N]; simpa [Xwalk] using hX_mul_M jc.1 jc.2 L 0
      rw [h1]
      apply Fin.ext
      have hval : (((L : Fin k) * Xwalk jc.1 jc.2 M).val) = (L * (u * M)) % k := by
        rw [Fin.val_mul, Fin.val_natCast, hu_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hval, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]
      have heq : L * (u * M) = k * (u / 2) + N := by
        have h2u : 2 * (u / 2) + 1 = u := by omega
        calc L * (u * M) = L * ((2 * (u / 2) + 1) * M) := by rw [h2u]
          _ = (2 * (L * M)) * (u / 2) + L * M := by ring
          _ = k * (u / 2) + N := by rw [← hk_eq]
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : N < k)]
    hstep_odd := by
      intro t _
      rw [hX_succ, add_sub_cancel_left]; exact hstepAt_odd jc.1 jc.2 t
    htrans := by
      intro t1 ht1 t2 ht2 ht1p ht2p hsum
      rw [hk_div2] at ht1 ht2
      obtain ⟨u, hu_eq, hu_odd⟩ := hDelta_props jc.1 jc.2
      have hmul_val : ∀ n : ℕ, (((n : Fin k) * Xwalk jc.1 jc.2 M).val) = (n * (u * M)) % k := fun n => by
        rw [Fin.val_mul, Fin.val_natCast, hu_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      let a1 := t1 / M; let r1 := t1 % M
      let a2 := t2 / M; let r2 := t2 % M
      have ha1 : a1 < L := Nat.div_lt_of_lt_mul (by dsimp [N] at ht1; linarith)
      have ha2 : a2 < L := Nat.div_lt_of_lt_mul (by dsimp [N] at ht2; linarith)
      have hr1 : r1 < M := Nat.mod_lt _ hM_pos
      have hr2 : r2 < M := Nat.mod_lt _ hM_pos
      have ht1_eq : t1 = a1 * M + r1 := by dsimp [a1, r1]; rw [mul_comm]; exact (Nat.div_add_mod t1 M).symm
      have ht2_eq : t2 = a2 * M + r2 := by dsimp [a2, r2]; rw [mul_comm]; exact (Nat.div_add_mod t2 M).symm
      -- Reduce `X t1 + X t2 = 0` mod `M` to get `π r1 + π r2 = 0`!
      have hpi_sum : π jc.1 r1 + π jc.1 r2 = 0 := by
        apply Fin.ext
        have hval := congrArg Fin.val hsum
        have hkM : M ∣ k := ⟨2 ^ e, by dsimp [k]; ring⟩
        have hm0 : ((Xwalk jc.1 jc.2 t1).val + (Xwalk jc.1 jc.2 t2).val) % M = 0 := by
          have : (Xwalk jc.1 jc.2 t1 + Xwalk jc.1 jc.2 t2).val % M = 0 := by rw [hval]; simp
          rw [Fin.val_add, Nat.mod_mod_of_dvd _ hkM] at this; exact this
        rw [Nat.add_mod, hX_modM, hX_modM] at hm0
        simpa [Fin.val_add, r1, r2] using hm0
      have hpi_neg : π jc.1 r2 = -(π jc.1 r1) := eq_neg_of_add_eq_zero_right hpi_sum
      have hpi_bij := (C jc.1).orbit_bijective
      rcases Nat.eq_zero_or_pos r1 with hr10 | hr1p
      · have hr20 : r2 = 0 := by
          have h1 : π jc.1 r2 = π jc.1 0 := by rw [hpi_neg, hr10]; simp [π]
          have h2 : (⟨r2, hr2⟩ : Fin M) = ⟨0, hM_pos⟩ := hpi_bij.1 h1
          exact congrArg Fin.val h2
        have ha1p : 0 < a1 := by nlinarith
        have ha2p : 0 < a2 := by nlinarith
        rw [ht1_eq, ht2_eq, hr10, hr20, hX_mul_M, hX_mul_M] at hsum
        have hsum' : ((a1 + a2 : ℕ) : Fin k) * Xwalk jc.1 jc.2 M = 0 := by
          have : Xwalk jc.1 jc.2 0 = 0 := by simp [Xwalk]
          rw [this, add_zero, add_zero] at hsum; rw [Nat.cast_add, add_mul]; exact hsum
        have hv := congrArg Fin.val hsum'
        rw [hmul_val, Fin.val_zero] at hv
        have hdvd : k ∣ (a1 + a2) * (u * M) := Nat.dvd_of_mod_eq_zero hv
        have hdvd2 : 2 ^ e ∣ (a1 + a2) * u := by
          have : 2 ^ e * M ∣ ((a1 + a2) * u) * M := by simpa [k, mul_assoc] using hdvd
          exact (mul_dvd_mul_iff_right (by omega : M ≠ 0)).mp this
        have hdvd3 : 2 ^ e ∣ (a1 + a2) := (h2pow_cop_odd u hu_odd e).dvd_of_dvd_mul_right hdvd2
        have hle := Nat.le_of_dvd (by omega) hdvd3; linarith [hpow2]
      · have hr2_eq : r2 = M - r1 := by
          have hap := (C jc.1).orbit_antipal r1 (le_of_lt hr1)
          have h1 : π jc.1 r2 = π jc.1 (M - r1) := by rw [hpi_neg]; exact hap.symm
          have h2 : (⟨r2, hr2⟩ : Fin M) = ⟨M - r1, by omega⟩ := hpi_bij.1 h1
          exact congrArg Fin.val h2
        rw [ht1_eq, ht2_eq, hr2_eq, hX_mul_M, hX_mul_M] at hsum
        have hsum' : ((a1 + a2 + 1 : ℕ) : Fin k) * Xwalk jc.1 jc.2 M = 0 := by
          have hp := hX_pal_sum jc.1 jc.2 r1 (le_of_lt hr1)
          calc ((a1 + a2 + 1 : ℕ) : Fin k) * Xwalk jc.1 jc.2 M
              = (a1 : Fin k) * Xwalk jc.1 jc.2 M + (a2 : Fin k) * Xwalk jc.1 jc.2 M + Xwalk jc.1 jc.2 M := by
                rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
            _ = (a1 : Fin k) * Xwalk jc.1 jc.2 M + (a2 : Fin k) * Xwalk jc.1 jc.2 M + (Xwalk jc.1 jc.2 r1 + Xwalk jc.1 jc.2 (M - r1)) := by rw [hp]
            _ = ((a1 : Fin k) * Xwalk jc.1 jc.2 M + Xwalk jc.1 jc.2 r1) + ((a2 : Fin k) * Xwalk jc.1 jc.2 M + Xwalk jc.1 jc.2 (M - r1)) := by abel
            _ = 0 := hsum
        have hv := congrArg Fin.val hsum'
        rw [hmul_val, Fin.val_zero] at hv
        have hdvd : k ∣ (a1 + a2 + 1) * (u * M) := Nat.dvd_of_mod_eq_zero hv
        have hdvd2 : 2 ^ e ∣ (a1 + a2 + 1) * u := by
          have : 2 ^ e * M ∣ ((a1 + a2 + 1) * u) * M := by simpa [k, mul_assoc] using hdvd
          exact (mul_dvd_mul_iff_right (by omega : M ≠ 0)).mp this
        have hdvd3 : 2 ^ e ∣ (a1 + a2 + 1) := (h2pow_cop_odd u hu_odd e).dvd_of_dvd_mul_right hdvd2
        have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd3; linarith [hpow2]
    hX_ne0 := by
      intro t ht htp h0
      rw [hk_div2] at ht
      obtain ⟨u, hu_eq, hu_odd⟩ := hDelta_props jc.1 jc.2
      have hmul_val : ∀ n : ℕ, (((n : Fin k) * Xwalk jc.1 jc.2 M).val) = (n * (u * M)) % k := fun n => by
        rw [Fin.val_mul, Fin.val_natCast, hu_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hr0 : t % M = 0 := by
        have h1 : (π jc.1 (t % M)).val = 0 := by rw [← hX_modM jc.1 jc.2 t, h0]; simp
        have h2 : (⟨t % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨0, hM_pos⟩ := (C jc.1).orbit_bijective.1 (Fin.ext h1)
        exact congrArg Fin.val h2
      let a := t / M
      have ht_eq : t = a * M := by dsimp [a]; rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hr0)).symm
      have ha_pos : 0 < a := by nlinarith
      have ha_lt : a < L := Nat.div_lt_of_lt_mul (by dsimp [N] at ht; linarith)
      have h1 : (a : Fin k) * Xwalk jc.1 jc.2 M = 0 := by
        have := hX_mul_M jc.1 jc.2 a 0; simp only [add_zero, show Xwalk jc.1 jc.2 0 = 0 by simp [Xwalk]] at this
        rw [← ht_eq, h0] at this; exact this.symm
      have hv := congrArg Fin.val h1
      rw [hmul_val, Fin.val_zero] at hv
      have hdvd : k ∣ a * (u * M) := Nat.dvd_of_mod_eq_zero hv
      have hdvd2 : 2 ^ e ∣ a * u := (mul_dvd_mul_iff_right (by omega : M ≠ 0)).mp (by simpa [k, mul_assoc] using hdvd)
      have hle := Nat.le_of_dvd ha_pos ((h2pow_cop_odd u hu_odd e).dvd_of_dvd_mul_right hdvd2); linarith [hpow2]
    hX_neN := by
      intro t ht htp hN
      rw [hk_div2] at ht hN
      obtain ⟨u, hu_eq, hu_odd⟩ := hDelta_props jc.1 jc.2
      have hmul_val : ∀ n : ℕ, (((n : Fin k) * Xwalk jc.1 jc.2 M).val) = (n * (u * M)) % k := fun n => by
        rw [Fin.val_mul, Fin.val_natCast, hu_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hr0 : t % M = 0 := by
        have h1 : (π jc.1 (t % M)).val = 0 := by
          rw [← hX_modM jc.1 jc.2 t, hN, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]
          dsimp [N]; exact Nat.mul_mod_left L M
        have h2 : (⟨t % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨0, hM_pos⟩ := (C jc.1).orbit_bijective.1 (Fin.ext h1)
        exact congrArg Fin.val h2
      let a := t / M
      have ht_eq : t = a * M := by dsimp [a]; rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hr0)).symm
      have ha_pos : 0 < a := by nlinarith
      have ha_lt : a < L := Nat.div_lt_of_lt_mul (by dsimp [N] at ht; linarith)
      have h1 : (a : Fin k) * Xwalk jc.1 jc.2 M = (N : Fin k) := by
        have := hX_mul_M jc.1 jc.2 a 0; simp only [add_zero, show Xwalk jc.1 jc.2 0 = 0 by simp [Xwalk]] at this
        rw [← ht_eq, hN] at this; exact this.symm
      have h2 : ((2 * a : ℕ) : Fin k) * Xwalk jc.1 jc.2 M = 0 := by
        have hmul := congrArg (((2 : ℕ) : Fin k) * ·) h1
        have h2N0 : ((2 : ℕ) : Fin k) * (N : Fin k) = 0 := by
          rw [← Nat.cast_mul, ← hk_eq]; simp
        rw [h2N0] at hmul
        rw [Nat.cast_mul, mul_assoc, hmul]
      have hv := congrArg Fin.val h2
      rw [hmul_val, Fin.val_zero] at hv
      have hdvd : k ∣ (2 * a) * (u * M) := Nat.dvd_of_mod_eq_zero hv
      have hdvd2 : 2 ^ e ∣ (2 * a) * u := (mul_dvd_mul_iff_right (by omega : M ≠ 0)).mp (by simpa [k, mul_assoc] using hdvd)
      have hle := Nat.le_of_dvd (by omega) ((h2pow_cop_odd u hu_odd e).dvd_of_dvd_mul_right hdvd2); linarith [hpow2]
    hX_inj := by
      intro t1 ht1 t2 ht2 heq
      change t1 < k / 2 at ht1; change t2 < k / 2 at ht2
      rw [hk_div2] at ht1 ht2
      obtain ⟨u, hu_eq, hu_odd⟩ := hDelta_props jc.1 jc.2
      have hmul_val : ∀ n : ℕ, (((n : Fin k) * Xwalk jc.1 jc.2 M).val) = (n * (u * M)) % k := fun n => by
        rw [Fin.val_mul, Fin.val_natCast, hu_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hr_eq : t1 % M = t2 % M := by
        have h1 : (π jc.1 (t1 % M)).val = (π jc.1 (t2 % M)).val := by rw [← hX_modM, ← hX_modM, heq]
        have h2 : (⟨t1 % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨t2 % M, Nat.mod_lt _ hM_pos⟩ :=
          (C jc.1).orbit_bijective.1 (Fin.ext h1)
        exact congrArg Fin.val h2
      set a1 := t1 / M; set a2 := t2 / M; set r := t1 % M
      have ha1 : a1 < L := Nat.div_lt_of_lt_mul (by dsimp [N] at ht1; linarith)
      have ha2 : a2 < L := Nat.div_lt_of_lt_mul (by dsimp [N] at ht2; linarith)
      have ht1_eq : t1 = a1 * M + r := by rw [mul_comm]; exact (Nat.div_add_mod t1 M).symm
      have ht2_eq : t2 = a2 * M + r := by rw [hr_eq, mul_comm]; exact (Nat.div_add_mod t2 M).symm
      rw [ht1_eq, ht2_eq, hX_mul_M, hX_mul_M] at heq
      have hmul_eq : (a1 : Fin k) * Xwalk jc.1 jc.2 M = (a2 : Fin k) * Xwalk jc.1 jc.2 M := add_right_cancel heq
      have ha_eq : a1 = a2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd : ((a2 - a1 : ℕ) : Fin k) * Xwalk jc.1 jc.2 M = 0 := by
            rw [Nat.cast_sub (le_of_lt hlt), sub_mul, hmul_eq, sub_self]
          have hv := congrArg Fin.val hd; rw [hmul_val, Fin.val_zero] at hv
          have hdvd : k ∣ (a2 - a1) * (u * M) := Nat.dvd_of_mod_eq_zero hv
          have hdvd2 : 2 ^ e ∣ (a2 - a1) * u := (mul_dvd_mul_iff_right (by omega : M ≠ 0)).mp (by simpa [k, mul_assoc] using hdvd)
          have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((h2pow_cop_odd u hu_odd e).dvd_of_dvd_mul_right hdvd2)
          rw [hpow2] at hle; have := Nat.sub_le a2 a1; omega
        · have hd : ((a1 - a2 : ℕ) : Fin k) * Xwalk jc.1 jc.2 M = 0 := by
            rw [Nat.cast_sub (le_of_lt hgt), sub_mul, hmul_eq, sub_self]
          have hv := congrArg Fin.val hd; rw [hmul_val, Fin.val_zero] at hv
          have hdvd : k ∣ (a1 - a2) * (u * M) := Nat.dvd_of_mod_eq_zero hv
          have hdvd2 : 2 ^ e ∣ (a1 - a2) * u := (mul_dvd_mul_iff_right (by omega : M ≠ 0)).mp (by simpa [k, mul_assoc] using hdvd)
          have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) ((h2pow_cop_odd u hu_odd e).dvd_of_dvd_mul_right hdvd2)
          rw [hpow2] at hle; have := Nat.sub_le a1 a2; omega
      rw [ht1_eq, ht2_eq, ha_eq]
  }
  -- Also prove `Xwalk j c t % N` is injective on `t < N` (for fixed `j, c`)!
  have hX_modN_inj : ∀ j c, ∀ t1 t2 : ℕ, t1 < N → t2 < N →
      (Xwalk j c t1).val % N = (Xwalk j c t2).val % N → t1 = t2 := by
    intro j c t1 t2 ht1 ht2 hmodN
    obtain ⟨u, hu_eq, hu_odd⟩ := hDelta_props j c
    have hNM : M ∣ N := ⟨L, by dsimp [N]; ring⟩
    have hr_eq : t1 % M = t2 % M := by
      have hm := congrArg (· % M) hmodN
      rw [Nat.mod_mod_of_dvd _ hNM, Nat.mod_mod_of_dvd _ hNM, hX_modM, hX_modM] at hm
      have h2 : (⟨t1 % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨t2 % M, Nat.mod_lt _ hM_pos⟩ :=
        (C j).orbit_bijective.1 (Fin.ext hm)
      exact congrArg Fin.val h2
    set a1 := t1 / M; set a2 := t2 / M; set r := t1 % M
    have ha1 : a1 < L := Nat.div_lt_of_lt_mul (by dsimp [N] at ht1; linarith)
    have ha2 : a2 < L := Nat.div_lt_of_lt_mul (by dsimp [N] at ht2; linarith)
    have ht1_eq : t1 = a1 * M + r := by rw [mul_comm]; exact (Nat.div_add_mod t1 M).symm
    have ht2_eq : t2 = a2 * M + r := by rw [hr_eq, mul_comm]; exact (Nat.div_add_mod t2 M).symm
    -- Show `Xwalk j c (a * M + r).val % N = (a * u * M + (Xwalk j c r).val) % N`!
    have hval_modN : ∀ a, (Xwalk j c (a * M + r)).val % N = (a * (u * M) + (Xwalk j c r).val) % N := by
      intro a
      rw [hX_mul_M, Fin.val_add, Nat.mod_mod_of_dvd _ ⟨2, by rw [mul_comm]; exact hk_eq⟩]
      have h1 : ((a : Fin k) * Xwalk j c M).val % N = (a * (u * M)) % N := by
        rw [Fin.val_mul, Fin.val_natCast, hu_eq, Nat.mod_mod_of_dvd _ ⟨2, by rw [mul_comm]; exact hk_eq⟩,
            Nat.mul_mod, Nat.mod_mod_of_dvd _ ⟨2, by rw [mul_comm]; exact hk_eq⟩, ← Nat.mul_mod]
      rw [Nat.add_mod, h1, ← Nat.add_mod]
    rw [ht1_eq, ht2_eq, hval_modN a1, hval_modN a2] at hmodN
    have ha_eq : a1 = a2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : ((a2 - a1) * (u * M)) % N = 0 := by
          have hadd : (a2 - a1) * (u * M) + (a1 * (u * M) + (Xwalk j c r).val) =
              a2 * (u * M) + (Xwalk j c r).val := by zify [le_of_lt hlt]; ring
          exact mod_eq_zero_of_add_mod_eq hN_pos (by rw [hadd, ← hmodN])
        have hdvd : L * M ∣ ((a2 - a1) * u) * M := by simpa [N, mul_assoc] using Nat.dvd_of_mod_eq_zero hdiff
        have hdvd2 : L ∣ (a2 - a1) * u := (mul_dvd_mul_iff_right (by omega : M ≠ 0)).mp hdvd
        have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((h2pow_cop_odd u hu_odd (e - 1)).dvd_of_dvd_mul_right hdvd2)
        have hle' : L ≤ a2 - a1 := hle
        have := Nat.sub_le a2 a1; omega
      · have hdiff : ((a1 - a2) * (u * M)) % N = 0 := by
          have hadd : (a1 - a2) * (u * M) + (a2 * (u * M) + (Xwalk j c r).val) =
              a1 * (u * M) + (Xwalk j c r).val := by zify [le_of_lt hgt]; ring
          exact mod_eq_zero_of_add_mod_eq hN_pos (by rw [hadd, hmodN])
        have hdvd : L * M ∣ ((a1 - a2) * u) * M := by simpa [N, mul_assoc] using Nat.dvd_of_mod_eq_zero hdiff
        have hdvd2 : L ∣ (a1 - a2) * u := (mul_dvd_mul_iff_right (by omega : M ≠ 0)).mp hdvd
        have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) ((h2pow_cop_odd u hu_odd (e - 1)).dvd_of_dvd_mul_right hdvd2)
        have hle' : L ≤ a1 - a2 := hle
        have := Nat.sub_le a1 a2; omega
    rw [ht1_eq, ht2_eq, ha_eq]
  -- Reindex `Fin S.card × Fin L` via `finProdFinEquiv`!
  let eIdx : Fin (S.card * L) ≃ Fin S.card × Fin L := finProdFinEquiv.symm
  refine ⟨S.card * L, fun idx => Wpair (eIdx idx), ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hliftPos_disj, Finset.card_image_of_injective _ neg_injective, hliftPos_card]; ring
  · intro idx t
    have hst : (Wpair (eIdx idx)).X (t.val + 1) - (Wpair (eIdx idx)).X t.val = stepAt (eIdx idx).1 (eIdx idx).2 t.val := by
      dsimp [Wpair]; rw [hX_succ, add_sub_cancel_left]
    rw [hst]
    exact ⟨Finset.mem_union_left _ (hstepAt_mem _ _ _),
           Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hstepAt_mem _ _ _))⟩
  · intro p1 p2 heq
    rcases p1 with ⟨idx1, t1, b1⟩; rcases p2 with ⟨idx2, t2, b2⟩
    let j1 := (eIdx idx1).1; let c1 := (eIdx idx1).2
    let j2 := (eIdx idx2).1; let c2 := (eIdx idx2).2
    have hst1 : (Wpair (eIdx idx1)).X (t1.val + 1) - (Wpair (eIdx idx1)).X t1.val = stepAt j1 c1 t1.val := by
      dsimp [Wpair, j1, c1]; rw [hX_succ, add_sub_cancel_left]
    have hst2 : (Wpair (eIdx idx2)).X (t2.val + 1) - (Wpair (eIdx idx2)).X t2.val = stepAt j2 c2 t2.val := by
      dsimp [Wpair, j2, c2]; rw [hX_succ, add_sub_cancel_left]
    have hsnd := congrArg Prod.snd heq
    have hfst := congrArg Prod.fst heq
    dsimp only at hsnd hfst
    have hb : b1 = b2 := by
      cases b1 <;> cases b2
      · rfl
      · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, hst1, hst2] at hsnd
        exact Finset.disjoint_left.mp hliftPos_disj (hstepAt_mem j1 c1 t1.val)
          (hsnd ▸ Finset.mem_image_of_mem _ (hstepAt_mem j2 c2 t2.val))
      · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, hst1, hst2] at hsnd
        exact Finset.disjoint_left.mp hliftPos_disj (hstepAt_mem j2 c2 t2.val)
          (hsnd.symm ▸ Finset.mem_image_of_mem _ (hstepAt_mem j1 c1 t1.val))
      · rfl
    subst hb
    have hstep_eq : stepAt j1 c1 t1.val = stepAt j2 c2 t2.val := by
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte, hst1, hst2] at hsnd; exact hsnd
      · simp only [↓reduceIte, hst1, hst2] at hsnd; exact neg_inj.mp hsnd
    -- From `stepAt j1 c1 t1 = stepAt j2 c2 t2`, get `step (C j1).σ (π j1 (t1%M)) = step (C j2).σ (π j2 (t2%M))` AND `c1 = c2`!
    have hpair_eq : (step (C j1).σ (π j1 (t1.val % M)), c1.val) = (step (C j2).σ (π j2 (t2.val % M)), c2.val) := by
      apply hembed_inj
      · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
        exact ⟨hC_mem _ j1, c1.isLt⟩
      · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
        exact ⟨hC_mem _ j2, c2.isLt⟩
      · exact hstep_eq
    have hc_eq : c1 = c2 := Fin.ext (congrArg Prod.snd hpair_eq)
    have hstepM_eq : step (C j1).σ (π j1 (t1.val % M)) = step (C j2).σ (π j2 (t2.val % M)) := congrArg Prod.fst hpair_eq
    -- Also show `(Xwalk j1 c1 t1).val % N = (Xwalk j2 c2 t2).val % N` (both for `b1 = false` and `b1 = true`)!
    have hX_modN_eq : (Xwalk j1 c1 t1.val).val % N = (Xwalk j2 c2 t2.val).val % N := by
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte] at hfst
        rw [← hk_div2]; exact hfst
      · simp only [↓reduceIte] at hfst
        have h1 : (Xwalk j1 c1 (t1.val + 1)).val % N = (Xwalk j2 c2 (t2.val + 1)).val % N := by
          rw [← hk_div2]; exact hfst
        rw [hX_succ, hX_succ, hstep_eq] at h1
        have hmodN : ∀ a b : Fin k, (a + b).val % N = (a.val % N + b.val % N) % N := by
          intro a b; rw [Fin.val_add, Nat.mod_mod_of_dvd _ ⟨2, by rw [mul_comm]; exact hk_eq⟩, Nat.add_mod]
        rw [hmodN (Xwalk j1 c1 t1.val), hmodN (Xwalk j2 c2 t2.val)] at h1
        exact mod_eq_of_add_mod_eq hN_pos h1
    -- Mod `M`, `π j1 (t1 % M) = π j2 (t2 % M)`, so by `StepDecomp` injectivity, `j1 = j2`!
    have hNM : M ∣ N := ⟨L, by dsimp [N]; ring⟩
    have hpi_eq : π j1 (t1.val % M) = π j2 (t2.val % M) := by
      apply Fin.ext
      have hm := congrArg (· % M) hX_modN_eq
      rw [Nat.mod_mod_of_dvd _ hNM, Nat.mod_mod_of_dvd _ hNM, hX_modM, hX_modM] at hm
      exact hm
    have hj_eq : j1 = j2 := by
      rw [hpi_eq] at hstepM_eq
      exact hC_inj (π j2 (t2.val % M)) hstepM_eq
    have hidx_eq : idx1 = idx2 := eIdx.injective (Prod.ext hj_eq hc_eq)
    have ht_eq : t1 = t2 := by
      have hmod : (Xwalk j2 c2 t1.val).val % N = (Xwalk j2 c2 t2.val).val % N := by
        simpa [hj_eq, hc_eq] using hX_modN_eq
      exact Fin.ext (hX_modN_inj j2 c2 t1.val t2.val (hk_div2 ▸ t1.isLt) (hk_div2 ▸ t2.isLt) hmod)
    exact Prod.ext hidx_eq (Prod.ext ht_eq rfl)

/-! ### Closed-form zig-zag `EvenDecomp.zigzag_e2` for `k = 4 * M` (`{±M, ±(2*M - 1)}`) -/

set_option maxHeartbeats 800000 in
private lemma EvenDecomp.zigzag_e2 {M : ℕ} [NeZero (4 * M)]
    (hM5 : 5 ≤ M) (hM_odd : M % 2 = 1) :
    let s1 : Fin (4 * M) := (M : Fin (4 * M))
    let u : Fin (4 * M) := ((2 * M - 1 : ℕ) : Fin (4 * M))
    EvenDecomp (4 * M) ({s1, -s1, u, -u} : Finset (Fin (4 * M))) := by
  intro s1 u
  let k := 4 * M
  let N := 2 * M
  let t := (M - 1) / 2
  have hk_def : k = 4 * M := rfl
  have hN_def : N = 2 * M := rfl
  have ht_def : t = (M - 1) / 2 := rfl
  have hM_eq : M = 2 * t + 1 := by omega
  have ht2 : 2 ≤ t := by omega
  have hk_div2 : k / 2 = N := by omega
  have hk_even : k % 2 = 0 := by omega
  let eu : Fin k := if t % 2 = 0 then u else -u
  have hM_add : ∀ a b : ℕ, (((a + b) * M : ℕ) : Fin k) = ((a * M : ℕ) : Fin k) + ((b * M : ℕ) : Fin k) :=
    fun a b => by rw [add_mul, Nat.cast_add]
  -- Basic arithmetic of `s1`, `u`, `eu` in `Fin (4 * M)`!
  have hs1_val : s1.val = M := by
    dsimp [s1]; exact Nat.mod_eq_of_lt (by omega)
  have hu_val : u.val = 2 * M - 1 := by
    dsimp [u]; exact Nat.mod_eq_of_lt (by omega)
  have hns1_val : (-s1).val = 3 * M := by
    rw [fin_val_neg_of_ne_zero s1 (by omega), hs1_val]; omega
  have hnu_val : (-u).val = 2 * M + 1 := by
    rw [fin_val_neg_of_ne_zero u (by omega), hu_val]; omega
  have heu_val : eu.val = if t % 2 = 0 then 2 * M - 1 else 2 * M + 1 := by
    dsimp [eu]; split_ifs <;> [exact hu_val; exact hnu_val]
  have heu_odd : eu.val % 2 = 1 := by rw [heu_val]; split_ifs <;> omega
  have hs1_odd : s1.val % 2 = 1 := by rw [hs1_val]; exact hM_odd
  have hns1_odd : (-s1).val % 2 = 1 := by rw [hns1_val]; omega
  have hneu_odd : (-eu).val % 2 = 1 := by
    rw [fin_val_neg_of_ne_zero eu (by omega)]; omega
  have hset_eq : ({s1, -s1, u, -u} : Finset (Fin k)) = {s1, -s1, eu, -eu} := by
    dsimp [eu]; split_ifs
    · rfl
    · ext x; simp [or_comm, or_left_comm, or_assoc]
  have hcard4 : ({s1, -s1, u, -u} : Finset (Fin k)).card = 4 := by
    have h1 : s1 ≠ -s1 := fun h => by have := congrArg Fin.val h; omega
    have h2 : s1 ≠ u := fun h => by have := congrArg Fin.val h; omega
    have h3 : s1 ≠ -u := fun h => by have := congrArg Fin.val h; omega
    have h4 : -s1 ≠ u := fun h => by have := congrArg Fin.val h; omega
    have h5 : -s1 ≠ -u := fun h => by have := congrArg Fin.val h; omega
    have h6 : u ≠ -u := fun h => by have := congrArg Fin.val h; omega
    simp [Finset.card_insert_of_notMem, h1, h2, h3, h4, h5, h6]
  have hM_mul_u : (M : Fin k) * u = s1 := by
    apply Fin.ext
    rw [hs1_val, Fin.val_mul, Fin.val_natCast, hu_val, Nat.mod_eq_of_lt (by omega : M < k)]
    have hmul : M * (2 * M - 1) = k * t + M := by
      zify [show 1 ≤ 2 * M by omega]; rw [hk_def, hM_eq]; push_cast; ring
    rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : M < k)]
  have hM_mul_eu : (M : Fin k) * eu = ((if t % 2 = 0 then M else 3 * M : ℕ) : Fin k) := by
    dsimp [eu]; split_ifs with ht
    · rw [hM_mul_u]
    · rw [mul_neg, hM_mul_u]; apply Fin.ext; rw [hns1_val, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h4M_zero : ∀ a : ℕ, (((a % 4) * M : ℕ) : Fin k) = ((a * M : ℕ) : Fin k) := by
    intro a; apply Fin.ext
    simp only [Fin.val_natCast]
    have heq : a * M = k * (a / 4) + (a % 4) * M := by
      have := Nat.div_add_mod a 4; rw [hk_def]; nlinarith
    conv_rhs => rw [heq, Nat.mul_add_mod]
  have h4M_eq_iff : ∀ a b : ℕ, (((a * M : ℕ) : Fin k) = ((b * M : ℕ) : Fin k)) ↔ a % 4 = b % 4 := by
    intro a b
    rw [← h4M_zero a, ← h4M_zero b]
    have ha : (a % 4) * M < k := by rw [hk_def]; exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt a (by omega)) (by omega)
    have hb : (b % 4) * M < k := by rw [hk_def]; exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt b (by omega)) (by omega)
    constructor
    · intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) hv
    · intro h; rw [h]
  -- Core coordinate lemma: `a * M + c * eu = 0` in `Fin (4 * M)` forces `M ∣ c`!
  have hcoord_dvdM : ∀ a c : ℕ, ((a * M : ℕ) : Fin k) + (c : Fin k) * eu = 0 → M ∣ c := by
    intro a c h0
    have hv := congrArg Fin.val h0
    have hkM : M ∣ k := ⟨4, by dsimp [k]; ring⟩
    have hm0 : (((a * M : ℕ) : Fin k).val + ((c : Fin k) * eu).val) % M = 0 := by
      have : (((a * M : ℕ) : Fin k) + (c : Fin k) * eu).val % M = 0 := by rw [hv]; simp
      rw [Fin.val_add, Nat.mod_mod_of_dvd _ hkM] at this; exact this
    have h1 : ((a * M : ℕ) : Fin k).val % M = 0 := by
      rw [Fin.val_natCast, Nat.mod_mod_of_dvd _ hkM, Nat.mul_mod_left]
    have h2 : ((c : Fin k) * eu).val % M = (c * eu.val) % M := by
      rw [Fin.val_mul, Fin.val_natCast, Nat.mod_mod_of_dvd _ hkM, Nat.mul_mod,
          Nat.mod_mod_of_dvd _ hkM, ← Nat.mul_mod]
    rw [Nat.add_mod, h1, h2, zero_add, Nat.mod_mod] at hm0
    have hcop_eu : Nat.Coprime eu.val M := by
      rw [heu_val]; split_ifs
      · have he : 2 * M - 1 = 1 * M + (M - 1) := by omega
        rw [he, add_comm, Nat.coprime_add_mul_right_left]
        exact coprime_sub_self_q (by omega) (Nat.coprime_one_left M)
      · have he : 2 * M + 1 = 1 + 2 * M := by omega
        rw [he, Nat.coprime_add_mul_right_left]; exact Nat.coprime_one_left M
    exact hcop_eu.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hm0)
  have hcoord_eq_modM : ∀ a1 a2 c1 c2 : ℕ, c1 < M → c2 < M →
      ((a1 * M : ℕ) : Fin k) + (c1 : Fin k) * eu = ((a2 * M : ℕ) : Fin k) + (c2 : Fin k) * eu →
      c1 = c2 ∧ a1 % 4 = a2 % 4 := by
    intro a1 a2 c1 c2 hc1 hc2 heq
    have hc_eq : c1 = c2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 : (((a2 + 3 * (a1 % 4)) * M : ℕ) : Fin k) + ((c2 - c1 : ℕ) : Fin k) * eu = 0 := by
          have hsub : (((a2 * M : ℕ) : Fin k) - ((a1 * M : ℕ) : Fin k)) + ((c2 : Fin k) - (c1 : Fin k)) * eu = 0 := by
            have := sub_eq_zero.mpr heq.symm
            convert this using 1; ring
          rw [← Nat.cast_sub (le_of_lt hlt)] at hsub
          have ha_eq : ((a2 * M : ℕ) : Fin k) - ((a1 * M : ℕ) : Fin k) = (((a2 + 3 * (a1 % 4)) * M : ℕ) : Fin k) := by
            rw [← h4M_zero a1]
            have h40 : (((4 * (a1 % 4)) * M : ℕ) : Fin k) = 0 := by rw [← h4M_zero]; simp
            have hadd : (((a2 + 3 * (a1 % 4)) * M : ℕ) : Fin k) + (((a1 % 4) * M : ℕ) : Fin k) = ((a2 * M : ℕ) : Fin k) := by
              rw [← hM_add, show a2 + 3 * (a1 % 4) + a1 % 4 = a2 + 4 * (a1 % 4) by omega, hM_add, h40, add_zero]
            exact (eq_sub_of_add_eq hadd).symm
          rw [ha_eq] at hsub; exact hsub
        have := Nat.le_of_dvd (by omega) (hcoord_dvdM _ _ h0); omega
      · have h0 : (((a1 + 3 * (a2 % 4)) * M : ℕ) : Fin k) + ((c1 - c2 : ℕ) : Fin k) * eu = 0 := by
          have hsub : (((a1 * M : ℕ) : Fin k) - ((a2 * M : ℕ) : Fin k)) + ((c1 : Fin k) - (c2 : Fin k)) * eu = 0 := by
            have := sub_eq_zero.mpr heq
            convert this using 1; ring
          rw [← Nat.cast_sub (le_of_lt hgt)] at hsub
          have ha_eq : ((a1 * M : ℕ) : Fin k) - ((a2 * M : ℕ) : Fin k) = (((a1 + 3 * (a2 % 4)) * M : ℕ) : Fin k) := by
            rw [← h4M_zero a2]
            have h40 : (((4 * (a2 % 4)) * M : ℕ) : Fin k) = 0 := by rw [← h4M_zero]; simp
            have hadd : (((a1 + 3 * (a2 % 4)) * M : ℕ) : Fin k) + (((a2 % 4) * M : ℕ) : Fin k) = ((a1 * M : ℕ) : Fin k) := by
              rw [← hM_add, show a1 + 3 * (a2 % 4) + a2 % 4 = a1 + 4 * (a2 % 4) by omega, hM_add, h40, add_zero]
            exact (eq_sub_of_add_eq hadd).symm
          rw [ha_eq] at hsub; exact hsub
        have := Nat.le_of_dvd (by omega) (hcoord_dvdM _ _ h0); omega
    subst hc_eq
    exact ⟨rfl, (h4M_eq_iff a1 a2).mp (add_right_cancel heq)⟩
  -- Closed-form walk `Wfun` and its coordinates `(offW, colW)`!
  let Wfun (i : ℕ) : Fin k :=
    if i = 0 then 0
    else if i ≤ 3 * t + 1 then
      let q := (i - 1) / 3
      let r := (i - 1) % 3
      if r = 0 then (((2 * q + 1) * M : ℕ) : Fin k) + (q : Fin k) * eu
      else if r = 1 then (((2 * q + 1) * M : ℕ) : Fin k) + ((q + 1 : ℕ) : Fin k) * eu
      else ((q + 1 : ℕ) : Fin k) * eu
    else
      let m := i - (3 * t + 1)
      (((2 * t + 1) * M : ℕ) : Fin k) + ((t + m : ℕ) : Fin k) * eu
  let colW (i : ℕ) : ℕ :=
    if i = 0 then 0
    else if i ≤ 3 * t + 1 then
      let q := (i - 1) / 3
      if (i - 1) % 3 = 0 then q else q + 1
    else
      t + (i - (3 * t + 1))
  let offW (i : ℕ) : ℕ :=
    if i = 0 then 0
    else if i ≤ 3 * t + 1 then
      let q := (i - 1) / 3
      if (i - 1) % 3 = 2 then 0 else (2 * q + 1) % 4
    else
      (2 * t + 1) % 4
  have hW_coord : ∀ i, Wfun i = (((offW i) * M : ℕ) : Fin k) + (colW i : Fin k) * eu := by
    intro i; dsimp [Wfun, offW, colW]
    by_cases h0 : i = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0, if_neg h0]
      by_cases hle : i ≤ 3 * t + 1
      · rw [if_pos hle, if_pos hle, if_pos hle]
        have hr : (i - 1) % 3 = 0 ∨ (i - 1) % 3 = 1 ∨ (i - 1) % 3 = 2 := by omega
        rcases hr with hr0 | hr1 | hr2
        · simp only [hr0, ↓reduceIte, show (0 : ℕ) ≠ 2 by omega]; rw [h4M_zero]
        · simp only [hr1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega]; rw [h4M_zero]
        · simp only [hr2, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]; simp
      · rw [if_neg hle, if_neg hle, if_neg hle]; rw [h4M_zero]
  have hcolW_lt : ∀ i, i < N → colW i < M := by
    intro i hi; dsimp [colW]; split_ifs <;> omega
  have hoffW_ne2 : ∀ i, offW i % 4 ≠ 2 := by
    intro i; dsimp [offW]
    by_cases h0 : i = 0
    · rw [if_pos h0]; omega
    · rw [if_neg h0]
      by_cases hle : i ≤ 3 * t + 1
      · rw [if_pos hle]
        by_cases hr2 : (i - 1) % 3 = 2
        · rw [if_pos hr2]; omega
        · rw [if_neg hr2, Nat.mod_mod]; omega
      · rw [if_neg hle, Nat.mod_mod]; omega
  have hoffW_nz : ∀ i, 1 ≤ i → i < N → colW i = 0 → i = 1 ∧ offW i = 1 := by
    intro i hi1 hiN hc0
    dsimp [colW] at hc0
    rw [if_neg (by omega)] at hc0
    by_cases hle : i ≤ 3 * t + 1
    · rw [if_pos hle] at hc0
      by_cases hr0 : (i - 1) % 3 = 0
      · rw [if_pos hr0] at hc0
        have hi1' : i = 1 := by omega
        subst hi1'; refine ⟨rfl, ?_⟩
        first | rfl | (dsimp [offW]; rw [if_pos (by omega)]) | (simp [offW]; omega)
      · rw [if_neg hr0] at hc0; omega
    · rw [if_neg hle] at hc0; omega
  have hcoord_inj : ∀ i1 i2, 1 ≤ i1 → i1 < N → 1 ≤ i2 → i2 < N →
      colW i1 = colW i2 → offW i1 % 4 = offW i2 % 4 → i1 = i2 := by
    intro i1 i2 h1lo h1hi h2lo h2hi hcol hoff
    dsimp [colW] at hcol; dsimp [offW] at hoff
    split_ifs at hcol hoff <;> omega
  have hW_end : Wfun N = (N : Fin k) := by
    dsimp [Wfun]
    rw [if_neg (by omega), if_neg (by omega)]
    have htm : t + (N - (3 * t + 1)) = M := by omega
    rw [htm, hM_mul_eu]
    rw [← h4M_zero (2 * t + 1)]
    split_ifs with hte
    · have hm4 : (2 * t + 1) % 4 = 1 := by omega
      rw [hm4, one_mul, ← Nat.cast_add, show M + M = N by omega]
    · have hm4 : (2 * t + 1) % 4 = 3 := by omega
      rw [hm4, ← Nat.cast_add]; apply Fin.ext
      rw [Fin.val_natCast, Fin.val_natCast, show 3 * M + 3 * M = k * 1 + N by omega, Nat.mul_add_mod]
  -- Helper evaluation equations for `Wfun`:
  have hWfun_mid : ∀ i, 1 ≤ i → i ≤ 3 * t + 1 →
      Wfun i = if (i - 1) % 3 = 0 then (((2 * ((i - 1) / 3) + 1) * M : ℕ) : Fin k) + (((i - 1) / 3 : ℕ) : Fin k) * eu
        else if (i - 1) % 3 = 1 then (((2 * ((i - 1) / 3) + 1) * M : ℕ) : Fin k) + (((i - 1) / 3 + 1 : ℕ) : Fin k) * eu
        else (((i - 1) / 3 + 1 : ℕ) : Fin k) * eu := fun i h1 h2 => by
    dsimp [Wfun]; rw [if_neg (by omega), if_pos h2]
  have hWfun_tail : ∀ i, 3 * t + 1 ≤ i →
      Wfun i = (((2 * t + 1) * M : ℕ) : Fin k) + ((t + (i - (3 * t + 1)) : ℕ) : Fin k) * eu := by
    intro i hi
    by_cases heq : i = 3 * t + 1
    · subst heq
      rw [hWfun_mid (3 * t + 1) (by omega) le_rfl]
      rw [show (3 * t + 1 - 1) % 3 = 0 by omega, show (3 * t + 1 - 1) / 3 = t by omega,
          show 3 * t + 1 - (3 * t + 1) = 0 by omega, add_zero, if_pos rfl]
    · dsimp [Wfun]; rw [if_neg (by omega), if_neg (by omega)]
  -- Compute `Wfun (i + 1) - Wfun i` explicitly for every `i < N`!
  have hW_step : ∀ i < N, Wfun (i + 1) - Wfun i =
      if i = 0 then s1
      else if i < 3 * t + 1 then
        if (i - 1) % 3 = 0 then eu
        else if ((i - 1) / 3) % 2 = 0 then -s1 else s1
      else eu := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceIte, zero_add]
      rw [hWfun_mid 1 (by omega) (by omega)]
      simp [Wfun, s1]
    · by_cases hlt : i < 3 * t + 1
      · simp only [h0, hlt, ↓reduceIte]
        let q := (i - 1) / 3
        let r := (i - 1) % 3
        have hq_def : (i - 1) / 3 = q := rfl
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp [r]; omega
        rcases hr_cases with hr0 | hr1 | hr2
        · have hr0' : (i - 1) % 3 = 0 := hr0
          rw [if_pos hr0', hWfun_mid (i + 1) (by omega) (by omega), hWfun_mid i (by omega) (by omega)]
          rw [show (i + 1 - 1) / 3 = q by dsimp [q]; omega, show (i + 1 - 1) % 3 = 1 by omega, hq_def, hr0']
          simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
          rw [Nat.cast_add, Nat.cast_one]; ring
        · have hr1' : (i - 1) % 3 = 1 := hr1
          rw [if_neg (by omega), hWfun_mid (i + 1) (by omega) (by omega), hWfun_mid i (by omega) (by omega)]
          rw [show (i + 1 - 1) / 3 = q by dsimp [q]; omega, show (i + 1 - 1) % 3 = 2 by omega, hq_def, hr1']
          simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
          have hsub : ((q + 1 : ℕ) : Fin k) * eu - ((((2 * q + 1) * M : ℕ) : Fin k) + ((q + 1 : ℕ) : Fin k) * eu) =
              -(((2 * q + 1) * M : ℕ) : Fin k) := by abel
          rw [hsub, ← h4M_zero (2 * q + 1)]
          split_ifs with hqe
          · rw [show (2 * q + 1) % 4 = 1 by omega, one_mul]
          · rw [show (2 * q + 1) % 4 = 3 by omega]
            apply Fin.ext; rw [fin_val_neg_of_ne_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 3 * M < k), hs1_val]
            · omega
            · rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 3 * M < k)]; omega
        · have hr2' : (i - 1) % 3 = 2 := hr2
          rw [if_neg (by omega), hWfun_mid (i + 1) (by omega) (by omega), hWfun_mid i (by omega) (by omega)]
          rw [show (i + 1 - 1) / 3 = q + 1 by dsimp [q]; omega, show (i + 1 - 1) % 3 = 0 by omega, hq_def, hr2']
          simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
          have hsub : ((((2 * (q + 1) + 1) * M : ℕ) : Fin k) + ((q + 1 : ℕ) : Fin k) * eu) - ((q + 1 : ℕ) : Fin k) * eu =
              (((2 * (q + 1) + 1) * M : ℕ) : Fin k) := by abel
          rw [hsub, ← h4M_zero (2 * (q + 1) + 1)]
          split_ifs with hqe
          · rw [show (2 * (q + 1) + 1) % 4 = 3 by omega]
            apply Fin.ext; rw [hns1_val, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 3 * M < k)]
          · rw [show (2 * (q + 1) + 1) % 4 = 1 by omega, one_mul]
      · simp only [h0, hlt, ↓reduceIte]
        rw [hWfun_tail (i + 1) (by omega), hWfun_tail i (by omega)]
        rw [show t + (i + 1 - (3 * t + 1)) = (t + (i - (3 * t + 1))) + 1 by omega, Nat.cast_add, Nat.cast_one]
        ring
  -- Build `W0 : EvenWalk k` (`Wfun`) and `W1 : EvenWalk k` (`-Wfun`)!
  let W0 : EvenWalk k := {
    X := Wfun
    hX0 := by simp [Wfun]
    hXN := by rw [hk_div2]; exact hW_end
    hstep_odd := by
      intro i hi; rw [hk_div2] at hi
      rw [hW_step i hi]; split_ifs <;> assumption
    htrans := by
      intro i1 hi1 i2 hi2 h1p h2p hsum
      rw [hk_div2] at hi1 hi2
      rw [hW_coord i1, hW_coord i2] at hsum
      have hcomb : (((offW i1 + offW i2) * M : ℕ) : Fin k) + ((colW i1 + colW i2 : ℕ) : Fin k) * eu = 0 := by
        rw [hM_add, Nat.cast_add, add_mul]
        convert hsum using 1; abel
      have hdvdM : M ∣ (colW i1 + colW i2) := hcoord_dvdM _ _ hcomb
      have hc1 : colW i1 < M := hcolW_lt i1 hi1
      have hc2 : colW i2 < M := hcolW_lt i2 hi2
      by_cases hsum0 : colW i1 + colW i2 = 0
      · have h1 := hoffW_nz i1 (by omega) hi1 (by omega)
        have h2 := hoffW_nz i2 (by omega) hi2 (by omega)
        rw [h1.2, h2.2, hsum0] at hcomb
        simp only [Nat.cast_zero, zero_mul, add_zero] at hcomb
        have h4 := (h4M_eq_iff (1 + 1) 0).mp (by simpa using hcomb)
        omega
      · have hsumM : colW i1 + colW i2 = M := by
          obtain ⟨q, hq⟩ := hdvdM
          have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq; omega
          have hq2 : q < 2 := by nlinarith
          have : q = 1 := by omega
          rw [this, mul_one] at hq; exact hq
        rw [hsumM, hM_mul_eu] at hcomb
        -- One of `colW i1, colW i2` is in `[1..t]` and the other is in `[t+1..M-1]`!
        have hbig_off : ∀ i, 1 ≤ i → i < N → t + 1 ≤ colW i → offW i = (2 * t + 1) % 4 := by
          intro i hi1 hiN hcb
          have hgt : 3 * t + 1 < i := by
            by_contra hle; dsimp [colW] at hcb; split_ifs at hcb <;> omega
          dsimp [offW]; rw [if_neg (by omega), if_neg (by omega)]
        have hsum_4 : (offW i1 + offW i2 + (if t % 2 = 0 then 1 else 3)) % 4 = 0 := by
          have hcomb' : (((offW i1 + offW i2 + (if t % 2 = 0 then 1 else 3)) * M : ℕ) : Fin k) = 0 := by
            split_ifs at hcomb ⊢
            · rw [hM_add, one_mul]; exact hcomb
            · rw [hM_add]; exact hcomb
          exact (h4M_eq_iff _ 0).mp (by simpa using hcomb')
        have hc1_ne0 : colW i1 ≠ 0 := by omega
        have hc2_ne0 : colW i2 ≠ 0 := by omega
        by_cases h1big : t + 1 ≤ colW i1
        · have ho1 := hbig_off i1 (by omega) hi1 h1big
          have hne2 := hoffW_ne2 i2
          split_ifs at hsum_4 <;> omega
        · have h2big : t + 1 ≤ colW i2 := by omega
          have ho2 := hbig_off i2 (by omega) hi2 h2big
          have hne2 := hoffW_ne2 i1
          split_ifs at hsum_4 <;> omega
    hX_ne0 := by
      intro i hi hip h0
      rw [hk_div2] at hi
      rw [hW_coord i] at h0
      have hdvdM := hcoord_dvdM _ _ h0
      have hc := hcolW_lt i hi
      have hc0 : colW i = 0 := by
        by_contra hne; have := Nat.le_of_dvd (by omega) hdvdM; omega
      have h1 := hoffW_nz i (by omega) hi hc0
      rw [h1.2, hc0] at h0; simp only [Nat.cast_zero, zero_mul, add_zero] at h0
      have := (h4M_eq_iff 1 0).mp (by simpa using h0); omega
    hX_neN := by
      intro i hi hip hN
      rw [hk_div2] at hi hN
      rw [hW_coord i] at hN
      have heq : (((offW i) * M : ℕ) : Fin k) + (colW i : Fin k) * eu = (((2 * M : ℕ)) : Fin k) + (0 : Fin k) * eu := by
        simpa [N] using hN
      have ⟨hc0, hoff2⟩ := hcoord_eq_modM (offW i) 2 (colW i) 0 (hcolW_lt i hi) (by omega) heq
      have h1 := hoffW_nz i (by omega) hi hc0
      omega
    hX_inj := by
      intro i1 hi1 i2 hi2 heq
      change i1 < k / 2 at hi1; change i2 < k / 2 at hi2
      rw [hk_div2] at hi1 hi2
      by_cases h10 : i1 = 0
      · subst h10
        by_contra h20
        have h1 : Wfun 0 = 0 := by simp [Wfun]
        rw [h1] at heq
        have h0 := heq.symm
        rw [hW_coord i2] at h0
        have hc0 : colW i2 = 0 := by
          have hdvdM := hcoord_dvdM _ _ h0; have hc := hcolW_lt i2 hi2
          by_contra hne; have := Nat.le_of_dvd (by omega) hdvdM; omega
        have hnz := hoffW_nz i2 (by omega) hi2 hc0
        rw [hnz.2, hc0] at h0; simp only [Nat.cast_zero, zero_mul, add_zero] at h0
        have := (h4M_eq_iff 1 0).mp (by simpa using h0); omega
      · by_cases h20 : i2 = 0
        · subst h20
          have h1 : Wfun 0 = 0 := by simp [Wfun]
          rw [h1] at heq
          rw [hW_coord i1] at heq
          have hc0 : colW i1 = 0 := by
            have hdvdM := hcoord_dvdM _ _ heq; have hc := hcolW_lt i1 hi1
            by_contra hne; have := Nat.le_of_dvd (by omega) hdvdM; omega
          have hnz := hoffW_nz i1 (by omega) hi1 hc0
          rw [hnz.2, hc0] at heq; simp only [Nat.cast_zero, zero_mul, add_zero] at heq
          have := (h4M_eq_iff 1 0).mp (by simpa using heq); omega
        · rw [hW_coord i1, hW_coord i2] at heq
          have ⟨hc, ho⟩ := hcoord_eq_modM _ _ _ _ (hcolW_lt i1 hi1) (hcolW_lt i2 hi2) heq
          exact hcoord_inj i1 i2 (by omega) hi1 (by omega) hi2 hc ho
  }
  let W1 : EvenWalk k := {
    X := fun i => -(W0.X i)
    hX0 := by simp [W0.hX0]
    hXN := by
      rw [W0.hXN, hk_div2]
      apply Fin.ext
      rw [fin_val_neg_of_ne_zero (N : Fin k), Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]
      · omega
      · rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]; omega
    hstep_odd := by
      intro i hi
      have h1 : -(W0.X (i + 1)) - -(W0.X i) = -(W0.X (i + 1) - W0.X i) := by abel
      rw [h1]
      have hodd := W0.hstep_odd i hi
      rw [fin_val_neg_of_ne_zero _ (by omega)]; omega
    htrans := by
      intro i1 hi1 i2 hi2 h1p h2p hsum
      apply W0.htrans i1 hi1 i2 hi2 h1p h2p
      have : -(W0.X i1 + W0.X i2) = 0 := by convert hsum using 1; abel
      exact neg_eq_zero.mp this
    hX_ne0 := fun i hi hip h => W0.hX_ne0 i hi hip (neg_eq_zero.mp h)
    hX_neN := by
      intro i hi hip hN
      apply W0.hX_neN i hi hip
      have hnegN : -((k / 2 : ℕ) : Fin k) = ((k / 2 : ℕ) : Fin k) := by
        rw [hk_div2]; apply Fin.ext
        rw [fin_val_neg_of_ne_zero (N : Fin k), Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]
        · omega
        · rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]; omega
      have := congrArg (-·) hN; simpa [hnegN] using this
    hX_inj := fun i1 hi1 i2 hi2 heq => W0.hX_inj hi1 hi2 (neg_inj.mp heq)
  }
  -- Helper: `a.val % N = b.val % N ↔ a = b ∨ a = b + N` in `Fin (4 * M)`!
  have hmodN_iff : ∀ a b : Fin k, a.val % N = b.val % N ↔ a = b ∨ a = b + (N : Fin k) := by
    intro a b
    have hN_val : (N : Fin k).val = N := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro hm
      have ha : a.val < 2 * N := by have := a.isLt; omega
      have hb : b.val < 2 * N := by have := b.isLt; omega
      have hcases : a.val = b.val ∨ a.val = b.val + N ∨ b.val = a.val + N := by
        have h1 := Nat.div_add_mod a.val N
        have h2 := Nat.div_add_mod b.val N
        have haq : a.val / N = 0 ∨ a.val / N = 1 := by
          have hlt := Nat.div_lt_of_lt_mul (by linarith : a.val < N * 2)
          rcases Nat.eq_zero_or_pos (a.val / N) with h | h
          · exact Or.inl h
          · exact Or.inr (le_antisymm (Nat.le_of_lt_succ hlt) h)
        have hbq : b.val / N = 0 ∨ b.val / N = 1 := by
          have hlt := Nat.div_lt_of_lt_mul (by linarith : b.val < N * 2)
          rcases Nat.eq_zero_or_pos (b.val / N) with h | h
          · exact Or.inl h
          · exact Or.inr (le_antisymm (Nat.le_of_lt_succ hlt) h)
        rcases haq with ha0 | ha1 <;> rcases hbq with hb0 | hb1
        · rw [ha0] at h1; rw [hb0] at h2; omega
        · rw [ha0] at h1; rw [hb1] at h2; omega
        · rw [ha1] at h1; rw [hb0] at h2; omega
        · rw [ha1] at h1; rw [hb1] at h2; omega
      rcases hcases with h | h | h
      · left; exact Fin.ext h
      · right; apply Fin.ext; rw [Fin.val_add, hN_val, ← h, Nat.mod_eq_of_lt a.isLt]
      · right; apply Fin.ext; rw [Fin.val_add, hN_val, h, show a.val + N + N = k + a.val by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]
    · rintro (rfl | rfl)
      · rfl
      · rw [Fin.val_add, hN_val, Nat.mod_mod_of_dvd _ ⟨2, by dsimp [k, N]; ring⟩, Nat.add_mod_right]
  have hstep_ne_Ms : ∀ x y : Fin k, (x = s1 ∨ x = -s1) → (y = eu ∨ y = -eu) → x ≠ y := by
    intro x y hx hy heq
    have hxv : x.val = M ∨ x.val = 3 * M := by rcases hx with rfl | rfl <;> [exact Or.inl hs1_val; exact Or.inr hns1_val]
    have hyv : y.val = 2 * M - 1 ∨ y.val = 2 * M + 1 := by
      rcases hy with rfl | rfl
      · rw [heu_val]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      · rw [fin_val_neg_of_ne_zero eu (by omega), heu_val]; split_ifs <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
    have := congrArg Fin.val heq; omega
  -- Helper: `(a1 * M + c1 * eu) ≡ (a2 * M + c2 * eu) (mod N)` iff `c1 ≡ c2 (mod M)` and `a1 ≡ a2 (mod 2)` (for `c1, c2 < M`)!
  have hmodN_coord : ∀ a1 a2 c1 c2 : ℕ, c1 < M → c2 < M →
      (((a1 * M : ℕ) : Fin k) + (c1 : Fin k) * eu).val % N =
      (((a2 * M : ℕ) : Fin k) + (c2 : Fin k) * eu).val % N →
      c1 = c2 ∧ a1 % 2 = a2 % 2 := by
    intro a1 a2 c1 c2 hc1 hc2 hm
    rcases (hmodN_iff _ _).mp hm with h | h
    · have ⟨hc, ha⟩ := hcoord_eq_modM a1 a2 c1 c2 hc1 hc2 h
      exact ⟨hc, by omega⟩
    · have h' : ((a1 * M : ℕ) : Fin k) + (c1 : Fin k) * eu =
          (((a2 + 2) * M : ℕ) : Fin k) + (c2 : Fin k) * eu := by
        rw [hM_add]; dsimp [N] at h; rw [h]; abel
      have ⟨hc, ha⟩ := hcoord_eq_modM a1 (a2 + 2) c1 c2 hc1 hc2 h'
      exact ⟨hc, by omega⟩
  have hmodN_neg_coord : ∀ a1 a2 c1 c2 : ℕ, c1 < M → c2 < M →
      (((a1 * M : ℕ) : Fin k) + (c1 : Fin k) * eu).val % N =
      (-((((a2 * M : ℕ) : Fin k) + (c2 : Fin k) * eu))).val % N →
      (c1 + c2 = 0 ∧ (a1 + a2) % 2 = 0) ∨ (c1 + c2 = M ∧ (a1 + a2 + 1) % 2 = 0) := by
    intro a1 a2 c1 c2 hc1 hc2 hm
    have hsum_mod : (((a1 + a2) * M : ℕ) : Fin k) + ((c1 + c2 : ℕ) : Fin k) * eu = 0 ∨
        (((a1 + a2) * M : ℕ) : Fin k) + ((c1 + c2 : ℕ) : Fin k) * eu = (N : Fin k) := by
      rcases (hmodN_iff _ _).mp hm with h | h
      · left; rw [hM_add, Nat.cast_add, add_mul]; have := eq_neg_iff_add_eq_zero.mp h; convert this using 1; abel
      · right
        have h1 : (((a1 * M : ℕ) : Fin k) + (c1 : Fin k) * eu) + (((a2 * M : ℕ) : Fin k) + (c2 : Fin k) * eu) = (N : Fin k) := by
          rw [h]; abel
        rw [hM_add, Nat.cast_add, add_mul]; convert h1 using 1; abel
    have hdvdM : M ∣ (c1 + c2) := by
      rcases hsum_mod with h | h
      · exact hcoord_dvdM _ _ h
      · have h' : (((a1 + a2 + 2) * M : ℕ) : Fin k) + ((c1 + c2 : ℕ) : Fin k) * eu = 0 := by
          have h2 : (((a1 + a2) * M : ℕ) : Fin k) + ((c1 + c2 : ℕ) : Fin k) * eu + (N : Fin k) = 0 := by
            rw [h, ← Nat.cast_add, show N + N = k by omega]; simp
          rw [hM_add]; dsimp [N] at h2; rw [← h2]; abel
        exact hcoord_dvdM _ _ h'
    by_cases h0 : c1 + c2 = 0
    · left; refine ⟨h0, ?_⟩
      rw [h0] at hsum_mod; simp only [Nat.cast_zero, zero_mul, add_zero] at hsum_mod
      rcases hsum_mod with h | h
      · have := (h4M_eq_iff (a1 + a2) 0).mp (by simpa using h); omega
      · have := (h4M_eq_iff (a1 + a2) 2).mp (by simpa [N] using h); omega
    · right
      have hM : c1 + c2 = M := by
        obtain ⟨q, hq⟩ := hdvdM
        have hq0 : q ≠ 0 := by intro h0'; subst h0'; simp at hq; omega
        have hq2 : q < 2 := by nlinarith
        have : q = 1 := by omega
        rw [this, mul_one] at hq; exact hq
      refine ⟨hM, ?_⟩
      rw [hM, hM_mul_eu] at hsum_mod
      rcases hsum_mod with h | h
      · have h' : (((a1 + a2 + (if t % 2 = 0 then 1 else 3)) * M : ℕ) : Fin k) = 0 := by
          split_ifs at h ⊢
          · rw [hM_add, one_mul]; exact h
          · rw [hM_add]; exact h
        have := (h4M_eq_iff _ 0).mp (by simpa using h'); split_ifs at this <;> omega
      · have h' : (((a1 + a2 + (if t % 2 = 0 then 1 else 3)) * M : ℕ) : Fin k) = (((2 * M : ℕ)) : Fin k) := by
          split_ifs at h ⊢
          · rw [hM_add, one_mul]; exact h
          · rw [hM_add]; exact h
        have := (h4M_eq_iff _ 2).mp h'; split_ifs at this <;> omega
  -- Assemble `W : Fin 2 → EvenWalk k`!
  let W : Fin 2 → EvenWalk k := fun j => if j.val = 0 then W0 else W1
  refine ⟨2, W, by rw [hcard4], ?_, ?_⟩
  · intro j idx
    have hi : idx.val < N := hk_div2 ▸ idx.isLt
    have hstep0 : W0.X (idx.val + 1) - W0.X idx.val ∈ ({s1, -s1, eu, -eu} : Finset (Fin k)) := by
      change Wfun (idx.val + 1) - Wfun idx.val ∈ _
      rw [hW_step idx.val hi]; split_ifs <;> simp
    have hstep_neg0 : -(W0.X (idx.val + 1) - W0.X idx.val) ∈ ({s1, -s1, eu, -eu} : Finset (Fin k)) := by
      change -(Wfun (idx.val + 1) - Wfun idx.val) ∈ _
      rw [hW_step idx.val hi]; split_ifs <;> simp
    rw [hset_eq]; dsimp [W]; split_ifs
    · exact ⟨hstep0, hstep_neg0⟩
    · have h1 : W1.X (idx.val + 1) - W1.X idx.val = -(W0.X (idx.val + 1) - W0.X idx.val) := by
        dsimp [W1]; abel
      rw [h1, neg_neg]; exact ⟨hstep_neg0, hstep0⟩
  · -- Prove edge injectivity across `W 0 = W0` and `W 1 = W1`!
    intro p1 p2 heq
    rcases p1 with ⟨j1, idx1, b1⟩; rcases p2 with ⟨j2, idx2, b2⟩
    have hi1 : idx1.val < N := hk_div2 ▸ idx1.isLt
    have hi2 : idx2.val < N := hk_div2 ▸ idx2.isLt
    let st (j : Fin 2) (i : ℕ) : Fin k := (W j).X (i + 1) - (W j).X i
    have hst_eq : ∀ j : Fin 2, ∀ i < N, st j i = if j.val = 0 then Wfun (i + 1) - Wfun i else -(Wfun (i + 1) - Wfun i) := by
      intro j i _; dsimp [st, W]; split_ifs
      · rfl
      · dsimp [W1, W0]; abel
    -- Step 1: Identify whether the emitted step is in `{eu, -eu}` or `{s1, -s1}`!
    let isEuStep (i : ℕ) : Prop := (i ≠ 0 ∧ i < 3 * t + 1 ∧ (i - 1) % 3 = 0) ∨ 3 * t + 1 ≤ i
    have hisEu_iff : ∀ i < N, isEuStep i ↔ Wfun (i + 1) - Wfun i = eu := by
      intro i hi; rw [hW_step i hi]; dsimp [isEuStep]
      constructor
      · rintro (⟨h0, hlt, hr0⟩ | hge)
        · rw [if_neg h0, if_pos hlt, if_pos hr0]
        · rw [if_neg (by omega), if_neg (by omega)]
      · intro he
        by_cases h0 : i = 0
        · rw [if_pos h0] at he; exact False.elim (hstep_ne_Ms s1 eu (Or.inl rfl) (Or.inl rfl) he)
        · by_cases hlt : i < 3 * t + 1
          · rw [if_neg h0, if_pos hlt] at he
            by_cases hr0 : (i - 1) % 3 = 0
            · exact Or.inl ⟨h0, hlt, hr0⟩
            · rw [if_neg hr0] at he; split_ifs at he
              · exact False.elim (hstep_ne_Ms (-s1) eu (Or.inr rfl) (Or.inl rfl) he)
              · exact False.elim (hstep_ne_Ms s1 eu (Or.inl rfl) (Or.inl rfl) he)
          · exact Or.inr (by omega)
    have hnotEu_step : ∀ i < N, ¬isEuStep i → Wfun (i + 1) - Wfun i = s1 ∨ Wfun (i + 1) - Wfun i = -s1 := by
      intro i hi hne; rw [hW_step i hi]; dsimp [isEuStep] at hne
      split_ifs with h0 hlt hr0 hqe
      · exact Or.inl rfl
      · exfalso; exact hne (Or.inl ⟨h0, hlt, hr0⟩)
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exfalso; exact hne (Or.inr (by omega))
    have hsnd := congrArg Prod.snd heq
    have hfst := congrArg Prod.fst heq
    dsimp only at hsnd hfst
    have hsnd' : (if b1 then -(st j1 idx1.val) else st j1 idx1.val) =
        (if b2 then -(st j2 idx2.val) else st j2 idx2.val) := by
      cases b1 <;> cases b2 <;> exact hsnd
    have hisEu_eq : isEuStep idx1.val ↔ isEuStep idx2.val := by
      have hmem_eu : ∀ j : Fin 2, ∀ i < N, ∀ b : Bool,
          (isEuStep i → (if b then -(st j i) else st j i) = eu ∨ (if b then -(st j i) else st j i) = -eu) ∧
          (¬isEuStep i → (if b then -(st j i) else st j i) = s1 ∨ (if b then -(st j i) else st j i) = -s1) := by
        intro j i hi b
        constructor
        · intro heu; rw [hst_eq j i hi, (hisEu_iff i hi).mp heu]; cases b <;> split_ifs <;> simp
        · intro hne; rw [hst_eq j i hi]
          rcases hnotEu_step i hi hne with h | h <;> rw [h] <;> cases b <;> split_ifs <;> simp
      constructor
      · intro h1; by_contra h2
        exact hstep_ne_Ms _ _ ((hmem_eu j2 idx2.val hi2 b2).2 h2) ((hmem_eu j1 idx1.val hi1 b1).1 h1) hsnd'.symm
      · intro h2; by_contra h1
        exact hstep_ne_Ms _ _ ((hmem_eu j1 idx1.val hi1 b1).2 h1) ((hmem_eu j2 idx2.val hi2 b2).1 h2) hsnd'
    have hmodN_add : ∀ a b : Fin k, (a + b).val % N = (a.val % N + b.val % N) % N := fun a b => by
      rw [Fin.val_add, Nat.mod_mod_of_dvd _ ⟨2, by rw [hk_def, hN_def]; ring⟩, Nat.add_mod]
    have hcol_mid : ∀ j, 1 ≤ j → j ≤ 3 * t + 1 →
        colW j = if (j - 1) % 3 = 0 then (j - 1) / 3 else (j - 1) / 3 + 1 := fun j h1 h2 => by
      dsimp [colW]; rw [if_neg (by omega), if_pos h2]
    have hoff_mid : ∀ j, 1 ≤ j → j ≤ 3 * t + 1 →
        offW j = if (j - 1) % 3 = 2 then 0 else (2 * ((j - 1) / 3) + 1) % 4 := fun j h1 h2 => by
      dsimp [offW]; rw [if_neg (by omega), if_pos h2]
    by_cases hEu1 : isEuStep idx1.val
    · -- Case A: BOTH are `eu`-steps!
      have hEu2 : isEuStep idx2.val := hisEu_eq.mp hEu1
      -- Each `eu`-step `i` has a unique `c ∈ {0..M-1}` with `Wfun i ≡ M + c * eu (mod N)` and `Wfun (i+1) ≡ M + (c+1) * eu (mod N)`!
      let cEu (i : ℕ) : ℕ := if i < 3 * t + 1 then (i - 1) / 3 else t + (i - (3 * t + 1))
      have hcEu_lt : ∀ i < N, isEuStep i → cEu i < M := by
        intro i hi hEu; dsimp [cEu, isEuStep] at *; rcases hEu with ⟨_, _, _⟩ | _ <;> split_ifs <;> omega
      have hcEu_inj : ∀ i1 i2, i1 < N → i2 < N → isEuStep i1 → isEuStep i2 → cEu i1 = cEu i2 → i1 = i2 := by
        intro i1 i2 h1 h2 he1 he2 hc
        dsimp [cEu, isEuStep] at *; rcases he1 with ⟨_, _, _⟩ | _ <;> rcases he2 with ⟨_, _, _⟩ | _ <;> split_ifs at hc <;> omega
      have hW_eu_start : ∀ i < N, isEuStep i →
          (Wfun i).val % N = (((1 * M : ℕ) : Fin k) + (cEu i : Fin k) * eu).val % N := by
        intro i hi hEu
        rw [hW_coord i]
        have hcol : colW i = cEu i := by
          dsimp [colW, cEu, isEuStep] at *; rcases hEu with ⟨_, _, _⟩ | _ <;> split_ifs <;> omega
        have hoff : offW i % 2 = 1 := by
          dsimp [offW, isEuStep] at *; rcases hEu with ⟨_, _, _⟩ | _ <;> split_ifs <;> omega
        rw [hcol]
        have : offW i % 4 = 1 ∨ offW i % 4 = 3 := by omega
        rcases this with h1 | h3
        · rw [← h4M_zero (offW i), h1]
        · rw [← h4M_zero (offW i), h3]
          apply (hmodN_iff _ _).mpr; right
          have h3M : ((3 * M : ℕ) : Fin k) = ((1 * M : ℕ) : Fin k) + (N : Fin k) := by
            dsimp [N]; rw [← hM_add]
          rw [h3M]; abel
      have hW_eu_end : ∀ i < N, isEuStep i →
          (Wfun (i + 1)).val % N = (((1 * M : ℕ) : Fin k) + ((cEu i + 1 : ℕ) : Fin k) * eu).val % N := by
        intro i hi hEu
        have hadd : Wfun (i + 1) = Wfun i + eu := by
          rw [add_comm (Wfun i) eu]; exact eq_add_of_sub_eq ((hisEu_iff i hi).mp hEu)
        rw [hadd, hmodN_add, hW_eu_start i hi hEu, ← hmodN_add]
        have h1 : (((1 * M : ℕ) : Fin k) + ((cEu i + 1 : ℕ) : Fin k) * eu) =
            (((1 * M : ℕ) : Fin k) + (cEu i : Fin k) * eu) + eu := by
          rw [Nat.cast_add, Nat.cast_one]; ring
        rw [h1]
      -- Notice `cEu i + 1` can equal `M` (when `i = N - 1`, `cEu = M - 1`), in which case `1*M + M*eu ≡ 0*M + 0*eu (mod N)`!
      have hW_eu_end' : ∀ i < N, isEuStep i →
          (Wfun (i + 1)).val % N =
            if cEu i + 1 < M then (((1 * M : ℕ) : Fin k) + ((cEu i + 1 : ℕ) : Fin k) * eu).val % N
            else (((0 * M : ℕ) : Fin k) + (0 : Fin k) * eu).val % N := by
        intro i hi hEu
        rw [hW_eu_end i hi hEu]
        split_ifs with hlt
        · rfl
        · have heqM : cEu i + 1 = M := by have := hcEu_lt i hi hEu; omega
          rw [heqM, hM_mul_eu]
          have h1 : (((1 * M : ℕ) : Fin k) + ((if t % 2 = 0 then M else 3 * M : ℕ) : Fin k)) =
              if t % 2 = 0 then (N : Fin k) else 0 := by
            split_ifs
            · rw [one_mul, ← Nat.cast_add, show M + M = N by omega]
            · rw [one_mul, ← Nat.cast_add, show M + 3 * M = k by omega]; simp
          rw [h1]; split_ifs
          · apply (hmodN_iff _ _).mpr; right; simp
          · simp
      -- Check sign of emitted step: `+eu` iff `(j.val = 0) ↔ (b = false)`!
      have hsign_eu : (j1.val = 0 ↔ b1 = false) ↔ (j2.val = 0 ↔ b2 = false) := by
        have hval_s : ∀ j : Fin 2, ∀ i < N, ∀ b : Bool, isEuStep i →
            (if b then -(st j i) else st j i) = if (j.val = 0 ↔ b = false) then eu else -eu := by
          intro j i hi b hEu
          rw [hst_eq j i hi, (hisEu_iff i hi).mp hEu]
          cases b <;> by_cases hj : j.val = 0 <;> simp [hj]
        rw [hval_s j1 idx1.val hi1 b1 hEu1, hval_s j2 idx2.val hi2 b2 hEu2] at hsnd'
        have heu_ne : eu ≠ -eu := even_neg_ne_self hk_even eu (by omega) (by omega)
        split_ifs at hsnd' with h1 h2 h2
        · exact ⟨fun _ => h2, fun _ => h1⟩
        · exact False.elim (heu_ne hsnd')
        · exact False.elim (heu_ne hsnd'.symm)
        · exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
      -- Case split on `j1.val = j2.val` vs `j1.val ≠ j2.val`!
      by_cases hj : j1 = j2
      · subst hj
        have hb : b1 = b2 := by
          cases b1 <;> cases b2
          · rfl
          · exfalso; by_cases hj0 : j1.val = 0
            · exact Bool.noConfusion ((hsign_eu.mp (iff_of_true hj0 rfl)).mp hj0)
            · exact hj0 ((hsign_eu.mpr (iff_of_false hj0 Bool.noConfusion)).mpr rfl)
          · exfalso; by_cases hj0 : j1.val = 0
            · exact Bool.noConfusion ((hsign_eu.mpr (iff_of_true hj0 rfl)).mp hj0)
            · exact hj0 ((hsign_eu.mp (iff_of_false hj0 Bool.noConfusion)).mpr rfl)
          · rfl
        subst hb
        -- Same `j1`, same `b1` -> compare `cEu idx1` and `cEu idx2`!
        have hfst' : (Wfun (if b1 then idx1.val + 1 else idx1.val)).val % N =
            (Wfun (if b1 then idx2.val + 1 else idx2.val)).val % N := by
          have hneg_modN : ∀ x y : Fin k, (-x).val % N = (-y).val % N → x.val % N = y.val % N := by
            intro x y h
            rcases (hmodN_iff (-x) (-y)).mp h with h1 | h1
            · rw [neg_inj.mp h1]
            · apply (hmodN_iff x y).mpr; right
              have hnegN : -(N : Fin k) = (N : Fin k) := by
                apply Fin.ext; rw [fin_val_neg_of_ne_zero (N : Fin k), Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]
                · omega
                · rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]; omega
              have := congrArg (-·) h1; simpa [neg_add, hnegN] using this
          have hfstN : ((W j1).X (if b1 then idx1.val + 1 else idx1.val)).val % N =
              ((W j1).X (if b1 then idx2.val + 1 else idx2.val)).val % N := by
            rw [← hk_div2]; cases b1 <;> simpa using hfst
          cases b1 <;> dsimp [W, W0, W1] at hfstN
          · by_cases hj0 : j1.val = 0
            · simpa [hj0] using hfstN
            · exact hneg_modN _ _ (by simpa [hj0] using hfstN)
          · by_cases hj0 : j1.val = 0
            · simpa [hj0] using hfstN
            · exact hneg_modN _ _ (by simpa [hj0] using hfstN)
        have hc_eq : cEu idx1.val = cEu idx2.val := by
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte] at hfst'
            rw [hW_eu_start idx1.val hi1 hEu1, hW_eu_start idx2.val hi2 hEu2] at hfst'
            exact (hmodN_coord 1 1 (cEu idx1.val) (cEu idx2.val) (hcEu_lt _ hi1 hEu1) (hcEu_lt _ hi2 hEu2) hfst').1
          · simp only [↓reduceIte] at hfst'
            rw [hW_eu_end' idx1.val hi1 hEu1, hW_eu_end' idx2.val hi2 hEu2] at hfst'
            split_ifs at hfst' with h1 h2 h2
            · have := (hmodN_coord 1 1 _ _ h1 h2 hfst').1; omega
            · exfalso; have := (hmodN_coord 1 0 _ 0 h1 (by omega) hfst').2; omega
            · exfalso; have := (hmodN_coord 0 1 0 _ (by omega) h2 hfst').2; omega
            · have := hcEu_lt _ hi1 hEu1; have := hcEu_lt _ hi2 hEu2; omega
        have hi_eq : idx1 = idx2 := Fin.ext (hcEu_inj _ _ hi1 hi2 hEu1 hEu2 hc_eq)
        exact Prod.ext rfl (Prod.ext hi_eq rfl)
      · -- Opposite `j1 ≠ j2` (so opposite `b1 ≠ b2`!): `W0` edge vs `W1 = -W0` edge!
        exfalso
        -- Reduce to `W0_start(i_a) ≡ -W0_end(i_b) (mod N)`!
        have hneg_swap : ∀ x y : Fin k, (-x).val % N = y.val % N → x.val % N = (-y).val % N := by
          intro x y h
          rcases (hmodN_iff (-x) y).mp h with h1 | h1
          · rw [← h1, neg_neg]
          · apply (hmodN_iff x (-y)).mpr; right
            have hnegN : -(N : Fin k) = (N : Fin k) := by
              apply Fin.ext; rw [fin_val_neg_of_ne_zero (N : Fin k), Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]
              · omega
              · rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]; omega
            have := congrArg (-·) h1; simpa [neg_add, hnegN] using this
        have hcross : ∃ ia ib, ia < N ∧ ib < N ∧ isEuStep ia ∧ isEuStep ib ∧
            (Wfun ia).val % N = (-(Wfun (ib + 1))).val % N := by
          have hfstN : ((W j1).X (if b1 then idx1.val + 1 else idx1.val)).val % N =
              ((W j2).X (if b2 then idx2.val + 1 else idx2.val)).val % N := by
            rw [← hk_div2]; cases b1 <;> cases b2 <;> simpa using hfst
          have hj_cases : (j1.val = 0 ∧ j2.val = 1) ∨ (j1.val = 1 ∧ j2.val = 0) := by
            have := Fin.val_ne_of_ne hj; omega
          rcases hj_cases with ⟨h10, h21⟩ | ⟨h11, h20⟩
          · have h2ne0 : j2.val ≠ 0 := by omega
            cases b1 <;> cases b2
            · exfalso; exact h2ne0 ((hsign_eu.mp (iff_of_true h10 rfl)).mpr rfl)
            · simp only [Bool.false_eq_true, ↓reduceIte, W, h10, h2ne0, W0, W1] at hfstN
              exact ⟨idx1.val, idx2.val, hi1, hi2, hEu1, hEu2, hfstN⟩
            · simp only [Bool.false_eq_true, ↓reduceIte, W, h10, h2ne0, W0, W1] at hfstN
              exact ⟨idx2.val, idx1.val, hi2, hi1, hEu2, hEu1, hneg_swap _ _ hfstN.symm⟩
            · exfalso; exact Bool.noConfusion ((hsign_eu.mpr (iff_of_false h2ne0 Bool.noConfusion)).mp h10)
          · have h1ne0 : j1.val ≠ 0 := by omega
            cases b1 <;> cases b2
            · exfalso; exact h1ne0 ((hsign_eu.mpr (iff_of_true h20 rfl)).mpr rfl)
            · simp only [Bool.false_eq_true, ↓reduceIte, W, h1ne0, h20, W0, W1] at hfstN
              exact ⟨idx1.val, idx2.val, hi1, hi2, hEu1, hEu2, hneg_swap _ _ hfstN⟩
            · simp only [Bool.false_eq_true, ↓reduceIte, W, h1ne0, h20, W0, W1] at hfstN
              exact ⟨idx2.val, idx1.val, hi2, hi1, hEu2, hEu1, hfstN.symm⟩
            · exfalso; exact Bool.noConfusion ((hsign_eu.mp (iff_of_false h1ne0 Bool.noConfusion)).mp h20)
        obtain ⟨ia, ib, hia, hib, hEua, hEub, hcm⟩ := hcross
        have hneg_modN_eq : ∀ x y : Fin k, x.val % N = y.val % N → (-x).val % N = (-y).val % N := by
          intro x y h
          rcases (hmodN_iff x y).mp h with rfl | rfl
          · rfl
          · apply (hmodN_iff _ _).mpr; right
            have hnegN : -(N : Fin k) = (N : Fin k) := by
              apply Fin.ext; rw [fin_val_neg_of_ne_zero (N : Fin k), Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]
              · omega
              · rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]; omega
            rw [neg_add, hnegN]
        have hend := hW_eu_end' ib hib hEub
        rw [hW_eu_start ia hia hEua] at hcm
        by_cases hlt : cEu ib + 1 < M
        · rw [if_pos hlt] at hend
          rw [hneg_modN_eq _ _ hend] at hcm
          rcases hmodN_neg_coord 1 1 (cEu ia) (cEu ib + 1) (hcEu_lt ia hia hEua) hlt hcm with ⟨h0, _⟩ | ⟨_, hodd⟩ <;> omega
        · rw [if_neg hlt] at hend
          rw [hneg_modN_eq _ _ hend] at hcm
          rcases hmodN_neg_coord 1 0 (cEu ia) 0 (hcEu_lt ia hia hEua) (by omega) hcm with ⟨_, hodd⟩ | ⟨hM, _⟩
          · omega
          · have := hcEu_lt ia hia hEua; omega
    · -- Case B: BOTH are `±s1`-steps!
      have hEu2 : ¬isEuStep idx2.val := fun h => hEu1 (hisEu_eq.mpr h)
      -- Each `±s1`-step `i` is EITHER `i = 0` (col `0`) OR `i = 3*q + 2` (`r = 1`, col `q + 1`) OR `i = 3*q + 3` (`r = 2`, col `q + 1`) (`q < t`)!
      let cM (i : ℕ) : ℕ := if i = 0 then 0 else (i - 1) / 3 + 1
      have hcM_le : ∀ i < N, ¬isEuStep i → cM i ≤ t := by
        intro i hi hne; dsimp [cM, isEuStep] at *; split_ifs <;> omega
      -- Compute `(Wfun i) % N` and `(Wfun (i+1)) % N` in `(off, cM)` coordinates!
      have hW_M_coords : ∀ i < N, ¬isEuStep i →
          ((Wfun i).val % N = ((((if i = 0 ∨ (i - 1) % 3 = 2 then 0 else 1) * M : ℕ) : Fin k) + (cM i : Fin k) * eu).val % N) ∧
          ((Wfun (i + 1)).val % N = ((((if i = 0 ∨ (i - 1) % 3 = 2 then 1 else 0) * M : ℕ) : Fin k) + (cM i : Fin k) * eu).val % N) := by
        intro i hi hne
        have hcases : i = 0 ∨ (i < 3 * t + 1 ∧ ((i - 1) % 3 = 1 ∨ (i - 1) % 3 = 2)) := by
          dsimp [isEuStep] at hne; omega
        rcases hcases with rfl | ⟨hlt, hr1 | hr2⟩
        · simp only [true_or, ↓reduceIte, cM, Nat.cast_zero, zero_mul, add_zero, zero_add]
          constructor
          · simp [Wfun]
          · rw [hWfun_mid 1 (by omega) (by omega)]; simp
        · have hne0 : i ≠ 0 := by omega
          simp only [hne0, false_or, show (i - 1) % 3 ≠ 2 by omega, ↓reduceIte, cM]
          have h1 : (Wfun i).val % N = ((((1 : ℕ) * M : ℕ) : Fin k) + (((i - 1) / 3 + 1 : ℕ) : Fin k) * eu).val % N := by
            rw [hW_coord i]
            have hcol : colW i = (i - 1) / 3 + 1 := by rw [hcol_mid i (by omega) (by omega), if_neg (by omega)]
            have hoff : offW i % 2 = 1 := by rw [hoff_mid i (by omega) (by omega), if_neg (by omega)]; omega
            rw [hcol]
            have : offW i % 4 = 1 ∨ offW i % 4 = 3 := by omega
            rcases this with h1 | h3
            · rw [← h4M_zero (offW i), h1]
            · rw [← h4M_zero (offW i), h3]; apply (hmodN_iff _ _).mpr; right
              have h3M : ((3 * M : ℕ) : Fin k) = ((1 * M : ℕ) : Fin k) + (N : Fin k) := by dsimp [N]; rw [← hM_add]
              rw [h3M]; abel
          have h2 : (Wfun (i + 1)).val % N = ((((0 : ℕ) * M : ℕ) : Fin k) + (((i - 1) / 3 + 1 : ℕ) : Fin k) * eu).val % N := by
            rw [hW_coord (i + 1)]
            have hcol : colW (i + 1) = (i - 1) / 3 + 1 := by
              rw [hcol_mid (i + 1) (by omega) (by omega), if_neg (by omega)]; omega
            have hoff : offW (i + 1) = 0 := by
              rw [hoff_mid (i + 1) (by omega) (by omega), if_pos (by omega)]
            rw [hcol, hoff]
          exact ⟨h1, h2⟩
        · have hne0 : i ≠ 0 := by omega
          simp only [hne0, false_or, hr2, ↓reduceIte, cM]
          have h1 : (Wfun i).val % N = ((((0 : ℕ) * M : ℕ) : Fin k) + (((i - 1) / 3 + 1 : ℕ) : Fin k) * eu).val % N := by
            rw [hW_coord i]
            have hcol : colW i = (i - 1) / 3 + 1 := by rw [hcol_mid i (by omega) (by omega), if_neg (by omega)]
            have hoff : offW i = 0 := by rw [hoff_mid i (by omega) (by omega), if_pos hr2]
            rw [hcol, hoff]
          have h2 : (Wfun (i + 1)).val % N = ((((1 : ℕ) * M : ℕ) : Fin k) + (((i - 1) / 3 + 1 : ℕ) : Fin k) * eu).val % N := by
            rw [hW_coord (i + 1)]
            have hcol : colW (i + 1) = (i - 1) / 3 + 1 := by
              rw [hcol_mid (i + 1) (by omega) (by omega), if_pos (by omega)]; omega
            have hoff : offW (i + 1) % 2 = 1 := by
              rw [hoff_mid (i + 1) (by omega) (by omega), if_neg (by omega)]; omega
            rw [hcol]
            have : offW (i + 1) % 4 = 1 ∨ offW (i + 1) % 4 = 3 := by omega
            rcases this with h1' | h3'
            · rw [← h4M_zero (offW (i + 1)), h1']
            · rw [← h4M_zero (offW (i + 1)), h3']; apply (hmodN_iff _ _).mpr; right
              have h3M : ((3 * M : ℕ) : Fin k) = ((1 * M : ℕ) : Fin k) + (N : Fin k) := by dsimp [N]; rw [← hM_add]
              rw [h3M]; abel
          exact ⟨h1, h2⟩
      -- Helper for `Wfun` or `-Wfun` parity of M-offset (`0` or `1`) at emitted endpoint!
      let endPar (i : ℕ) (b : Bool) : ℕ :=
        if b then (if i = 0 ∨ (i - 1) % 3 = 2 then 1 else 0)
        else (if i = 0 ∨ (i - 1) % 3 = 2 then 0 else 1)
      have hW_emit_coord : ∀ j : Fin 2, ∀ i < N, ¬isEuStep i → ∀ b : Bool,
          ((W j).X (if b then i + 1 else i)).val % N =
            (if j.val = 0 then (((endPar i b) * M : ℕ) : Fin k) + (cM i : Fin k) * eu
             else -((((endPar i b) * M : ℕ) : Fin k) + (cM i : Fin k) * eu)).val % N := by
        intro j i hi hne b
        have hneg_modN_eq : ∀ x y : Fin k, x.val % N = y.val % N → (-x).val % N = (-y).val % N := by
          intro x y h
          rcases (hmodN_iff x y).mp h with rfl | rfl
          · rfl
          · apply (hmodN_iff _ _).mpr; right
            have hnegN : -(N : Fin k) = (N : Fin k) := by
              apply Fin.ext; rw [fin_val_neg_of_ne_zero (N : Fin k), Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]
              · omega
              · rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]; omega
            rw [neg_add, hnegN]
        have ⟨h0, h1⟩ := hW_M_coords i hi hne
        dsimp [W, W0, W1, endPar]
        cases b <;> by_cases hj0 : j.val = 0
        · simp only [Bool.false_eq_true, ↓reduceIte, hj0]; exact h0
        · simp only [Bool.false_eq_true, ↓reduceIte, hj0]; exact hneg_modN_eq _ _ h0
        · simp only [↓reduceIte, hj0]; exact h1
        · simp only [↓reduceIte, hj0]; exact hneg_modN_eq _ _ h1
      have hfst_rw : ((W j1).X (if b1 then idx1.val + 1 else idx1.val)).val % N =
          ((W j2).X (if b2 then idx2.val + 1 else idx2.val)).val % N := by
        rw [← hk_div2]; cases b1 <;> cases b2 <;> simpa using hfst
      rw [hW_emit_coord j1 idx1.val hi1 hEu1 b1, hW_emit_coord j2 idx2.val hi2 hEu2 b2] at hfst_rw
      have h1_cases : idx1.val = 0 ∨ (idx1.val < 3 * t + 1 ∧ ((idx1.val - 1) % 3 = 1 ∨ (idx1.val - 1) % 3 = 2)) := by
        dsimp [isEuStep] at hEu1; omega
      have h2_cases : idx2.val = 0 ∨ (idx2.val < 3 * t + 1 ∧ ((idx2.val - 1) % 3 = 1 ∨ (idx2.val - 1) % 3 = 2)) := by
        dsimp [isEuStep] at hEu2; omega
      by_cases hj : j1 = j2
      · subst hj
        have ⟨hc_eq, hp_eq⟩ : cM idx1.val = cM idx2.val ∧ endPar idx1.val b1 % 2 = endPar idx2.val b2 % 2 := by
          have hc1 : cM idx1.val < M := by have := hcM_le _ hi1 hEu1; omega
          have hc2 : cM idx2.val < M := by have := hcM_le _ hi2 hEu2; omega
          by_cases hj0 : j1.val = 0
          · rw [if_pos hj0, if_pos hj0] at hfst_rw
            exact hmodN_coord _ _ _ _ hc1 hc2 hfst_rw
          · rw [if_neg hj0, if_neg hj0] at hfst_rw
            have hneg_cancel : ∀ x y : Fin k, (-x).val % N = (-y).val % N → x.val % N = y.val % N := by
              intro x y h
              rcases (hmodN_iff (-x) (-y)).mp h with h1 | h1
              · rw [neg_inj.mp h1]
              · apply (hmodN_iff x y).mpr; right
                have hnegN : -(N : Fin k) = (N : Fin k) := by
                  apply Fin.ext; rw [fin_val_neg_of_ne_zero (N : Fin k), Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]
                  · omega
                  · rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k)]; omega
                have := congrArg (-·) h1; simpa [neg_add, hnegN] using this
            exact hmodN_coord _ _ _ _ hc1 hc2 (hneg_cancel _ _ hfst_rw)
        -- Since `cM idx1 = cM idx2`, `Wfun (idx1+1) - Wfun idx1 = Wfun (idx2+1) - Wfun idx2` (same step sign!)
        have hstep_same : Wfun (idx1.val + 1) - Wfun idx1.val = Wfun (idx2.val + 1) - Wfun idx2.val := by
          rw [hW_step idx1.val hi1, hW_step idx2.val hi2]
          dsimp [cM] at hc_eq
          rcases h1_cases with h10 | ⟨h1lt, h1r⟩ <;> rcases h2_cases with h20 | ⟨h2lt, h2r⟩
          · rw [h10, h20]
          · exfalso; rw [if_pos h10, if_neg (by omega)] at hc_eq; omega
          · exfalso; rw [if_neg (by omega), if_pos h20] at hc_eq; omega
          · rw [if_neg (by omega), if_neg (by omega)] at hc_eq
            have hq : (idx1.val - 1) / 3 = (idx2.val - 1) / 3 := by omega
            rw [if_neg (by omega : idx1.val ≠ 0), if_pos h1lt, if_neg (by omega : (idx1.val - 1) % 3 ≠ 0),
                if_neg (by omega : idx2.val ≠ 0), if_pos h2lt, if_neg (by omega : (idx2.val - 1) % 3 ≠ 0), hq]
        have hb : b1 = b2 := by
          have hs1_ne : s1 ≠ -s1 := even_neg_ne_self hk_even s1 (by omega) (by omega)
          have hst_same : st j1 idx1.val = st j1 idx2.val := by rw [hst_eq j1 idx1.val hi1, hst_eq j1 idx2.val hi2, hstep_same]
          have hst_ne : st j1 idx1.val ≠ -(st j1 idx1.val) := by
            rw [hst_eq j1 idx1.val hi1]
            rcases hnotEu_step idx1.val hi1 hEu1 with h | h <;> rw [h] <;> split_ifs <;> simp [hs1_ne, hs1_ne.symm]
          cases b1 <;> cases b2
          · rfl
          · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at hsnd'; exact hst_ne (hsnd'.trans (congrArg (-·) hst_same.symm))
          · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at hsnd'; exact hst_ne (hst_same.trans hsnd'.symm)
          · rfl
        subst hb
        have hi_eq : idx1 = idx2 := by
          apply Fin.ext
          dsimp [cM, endPar] at hc_eq hp_eq
          rcases h1_cases with h10 | ⟨h1lt, h1r | h1r⟩ <;> rcases h2_cases with h20 | ⟨h2lt, h2r | h2r⟩
          · omega
          · rw [if_pos h10, if_neg (by omega)] at hc_eq; omega
          · rw [if_pos h10, if_neg (by omega)] at hc_eq; omega
          · rw [if_neg (by omega), if_pos h20] at hc_eq; omega
          · rw [if_neg (by omega), if_neg (by omega)] at hc_eq; omega
          · cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte, h1r, h2r, show idx1.val ≠ 0 by omega,
              show idx2.val ≠ 0 by omega, false_or, show (1 : ℕ) ≠ 2 by omega, or_true] at hp_eq <;> omega
          · rw [if_neg (by omega), if_pos h20] at hc_eq; omega
          · cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte, h1r, h2r, show idx1.val ≠ 0 by omega,
              show idx2.val ≠ 0 by omega, false_or, show (1 : ℕ) ≠ 2 by omega, or_true] at hp_eq <;> omega
          · rw [if_neg (by omega), if_neg (by omega)] at hc_eq; omega
        exact Prod.ext rfl (Prod.ext hi_eq rfl)
      · -- Opposite `j1 ≠ j2` (`W0` vs `W1 = -W0`): `cM idx1 + cM idx2 = 0` (since `cM ≤ t` => `cM1 + cM2 ≤ 2t < M`!)
        exfalso
        have hc1_le := hcM_le _ hi1 hEu1
        have hc2_le := hcM_le _ hi2 hEu2
        have hzero : cM idx1.val + cM idx2.val = 0 ∧ (endPar idx1.val b1 + endPar idx2.val b2) % 2 = 0 := by
          have hj_cases : (j1.val = 0 ∧ j2.val = 1) ∨ (j1.val = 1 ∧ j2.val = 0) := by
            have := Fin.val_ne_of_ne hj; omega
          rcases hj_cases with ⟨h10, h21⟩ | ⟨h11, h20⟩
          · rw [if_pos h10, if_neg (by omega)] at hfst_rw
            rcases hmodN_neg_coord _ _ _ _ (by omega) (by omega) hfst_rw with h | h <;> omega
          · rw [if_neg (by omega), if_pos h20] at hfst_rw
            rcases hmodN_neg_coord _ _ _ _ (by omega) (by omega) hfst_rw.symm with h | h <;> omega
        have hc0 : cM idx1.val = 0 ∧ cM idx2.val = 0 := by omega
        have hi10 : idx1.val = 0 := by have h1 := hc0.1; dsimp [cM] at h1; split_ifs at h1 <;> omega
        have hi20 : idx2.val = 0 := by have h2 := hc0.2; dsimp [cM] at h2; split_ifs at h2 <;> omega
        -- At `idx1 = idx2 = 0`: `endPar 0 b = if b then 1 else 0`, so `b1 = b2`, making signs opposite (`+s1` vs `-s1`)!
        have hb_eq : b1 = b2 := by
          have hpar := hzero.2; rw [hi10, hi20] at hpar; dsimp [endPar] at hpar
          cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte, true_or] at hpar <;> first | rfl | omega
        subst hb_eq
        have hs1_ne : s1 ≠ -s1 := even_neg_ne_self hk_even s1 (by omega) (by omega)
        have hst1 : st j1 idx1.val = if j1.val = 0 then s1 else -s1 := by
          rw [hst_eq j1 idx1.val hi1, hi10, hW_step 0 (by omega)]; simp
        have hst2 : st j2 idx2.val = if j2.val = 0 then s1 else -s1 := by
          rw [hst_eq j2 idx2.val hi2, hi20, hW_step 0 (by omega)]; simp
        have hj_cases : (j1.val = 0 ∧ j2.val = 1) ∨ (j1.val = 1 ∧ j2.val = 0) := by
          have := Fin.val_ne_of_ne hj; omega
        rw [hst1, hst2] at hsnd'
        cases b1 <;> rcases hj_cases with ⟨h10, h21⟩ | ⟨h11, h20⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, h10, show j2.val ≠ 0 by omega] at hsnd'; exact hs1_ne hsnd'
        · simp only [Bool.false_eq_true, ↓reduceIte, show j1.val ≠ 0 by omega, h20] at hsnd'; exact hs1_ne hsnd'.symm
        · simp only [↓reduceIte, h10, show j2.val ≠ 0 by omega, neg_neg] at hsnd'; exact hs1_ne hsnd'.symm
        · simp only [↓reduceIte, show j1.val ≠ 0 by omega, h20, neg_neg] at hsnd'; exact hs1_ne hsnd'

/-! ### Symmetric middle-half coset swap `EvenDecomp.coset_e3` for `k = 2^e * M` (`e ≥ 3`) -/

set_option maxHeartbeats 800000 in
private lemma EvenDecomp.coset_e3 {M e : ℕ} [NeZero (2 ^ e * M)]
    (hM5 : 5 ≤ M) (hM_odd : M % 2 = 1) (he3 : 3 ≤ e)
    (j : ℕ) (hj_odd : j % 2 = 1) (hj_lt : j < 2 ^ (e - 1))
    (u_s : Fin (2 ^ e * M))
    (hu_mod2e : u_s.val % (2 ^ e) = (j * M) % (2 ^ e))
    (hu_modM : u_s.val % M = 1 ∨ u_s.val % M = M - 1) :
    let s1 : Fin (2 ^ e * M) := ((j * M : ℕ) : Fin (2 ^ e * M))
    EvenDecomp (2 ^ e * M) ({s1, -s1, u_s, -u_s} : Finset (Fin (2 ^ e * M))) := by
  intro s1
  let k := 2 ^ e * M
  let L := 2 ^ (e - 1)
  let L2 := 2 ^ (e - 2)
  let L4 := 2 ^ (e - 3)
  let N := L * M
  have hL4_pos : 0 < L4 := Nat.pos_of_ne_zero (by positivity)
  have hL2_eq : L2 = 2 * L4 := by dsimp [L2, L4]; rw [show e - 2 = (e - 3) + 1 by omega, pow_succ, mul_comm]
  have hL_eq : L = 4 * L4 := by dsimp [L, L4]; rw [show e - 1 = (e - 3) + 2 by omega, pow_add]; ring
  have h2e_eq : 2 ^ e = 2 * L := by
    dsimp [L]; conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
  have hk_def : k = 2 ^ e * M := rfl
  have hk_eq : k = 2 * N := by dsimp [k, N]; rw [h2e_eq]; ring
  have hk_div2 : k / 2 = N := by rw [hk_eq, Nat.mul_div_cancel_left _ (by omega)]
  have hk_even : k % 2 = 0 := by rw [hk_eq]; omega
  have hM_pos : 0 < M := by omega
  have hL_pos : 0 < L := by omega
  have hN_pos : 0 < N := Nat.mul_pos hL_pos hM_pos
  have hN_even : N % 2 = 0 := by dsimp [N]; rw [hL_eq, show 4 * L4 * M = 2 * (2 * L4 * M) by ring]; omega
  have hs1_lt : j * M < k := by
    have : j < 2 ^ e := by omega
    exact Nat.mul_lt_mul_of_pos_right this hM_pos
  have hs1_val : s1.val = j * M := by dsimp [s1]; exact Nat.mod_eq_of_lt hs1_lt
  have hs1_odd : s1.val % 2 = 1 := by rw [hs1_val, Nat.mul_mod, hj_odd, hM_odd]
  have hu_odd : u_s.val % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ e := ⟨L, h2e_eq⟩
    have hm := congrArg (· % 2) hu_mod2e
    rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.mod_mod_of_dvd _ h2dvd, Nat.mul_mod, hj_odd, hM_odd] at hm
    exact hm
  have hs1_ne_neg : s1 ≠ -s1 := even_neg_ne_self hk_even s1 (by omega) (by omega)
  have hu_ne_neg : u_s ≠ -u_s := even_neg_ne_self hk_even u_s (by omega) (by omega)
  have hne_s1_u : s1 ≠ u_s ∧ s1 ≠ -u_s ∧ -s1 ≠ u_s ∧ -s1 ≠ -u_s := by
    have hs1_modM : s1.val % M = 0 := by rw [hs1_val]; exact Nat.mul_mod_left j M
    have hns1_modM : (-s1).val % M = 0 := by
      rw [fin_val_neg_of_ne_zero s1 (by omega), hs1_val]
      have hlt' : j * M ≤ 2 ^ e * M := le_of_lt hs1_lt
      have : k - j * M = (2 ^ e - j) * M := by rw [hk_def]; zify [show j ≤ 2 ^ e by omega, hlt']; ring
      rw [this]; exact Nat.mul_mod_left _ M
    have hnu_modM : (-u_s).val % M = 1 ∨ (-u_s).val % M = M - 1 := by
      rw [fin_val_neg_of_ne_zero u_s (by omega)]
      have h1 : (k - u_s.val + u_s.val) % M = 0 := by
        rw [Nat.sub_add_cancel (le_of_lt u_s.isLt)]; exact Nat.mul_mod_left _ M
      rcases hu_modM with h | h
      · right
        have h2 : (k - u_s.val + 1) % M = 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M), ← h, ← Nat.add_mod]; exact h1
        exact mod_neg_eq (by omega) (by omega) h2
      · left
        have h2 : (k - u_s.val + (M - 1)) % M = 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : M - 1 < M), ← h, ← Nat.add_mod]; exact h1
        have h3 := mod_neg_eq (by omega : 0 < M - 1) (by omega : M - 1 < M) h2
        rw [h3]; omega
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := congrArg (fun x : Fin k => x.val % M) h; rw [hs1_modM] at this; rcases hu_modM with hu | hu <;> omega
    · have := congrArg (fun x : Fin k => x.val % M) h; rw [hs1_modM] at this; rcases hnu_modM with hu | hu <;> omega
    · have := congrArg (fun x : Fin k => x.val % M) h; rw [hns1_modM] at this; rcases hu_modM with hu | hu <;> omega
    · have := congrArg (fun x : Fin k => x.val % M) h; rw [hns1_modM] at this; rcases hnu_modM with hu | hu <;> omega
  have hcard4 : ({s1, -s1, u_s, -u_s} : Finset (Fin k)).card = 4 := by
    simp [Finset.card_insert_of_notMem, hs1_ne_neg, hu_ne_neg, hne_s1_u.1, hne_s1_u.2.1, hne_s1_u.2.2.1, hne_s1_u.2.2.2]
  -- `u_s - s1` is divisible by `2 ^ e` and is `±1 (mod M)`!
  let δ : Fin k := u_s - s1
  have hδ_mod2e : δ.val % (2 ^ e) = 0 := by
    have h2e_dvd_k : 2 ^ e ∣ k := ⟨M, rfl⟩
    have hadd : (δ + s1).val % (2 ^ e) = u_s.val % (2 ^ e) := by dsimp [δ]; rw [sub_add_cancel]
    rw [Fin.val_add, Nat.mod_mod_of_dvd _ h2e_dvd_k, hs1_val, hu_mod2e] at hadd
    exact mod_eq_zero_of_add_mod_eq (by positivity) hadd
  have hδ_modM : δ.val % M = 1 ∨ δ.val % M = M - 1 := by
    have hM_dvd_k : M ∣ k := ⟨2 ^ e, by dsimp [k]; ring⟩
    have hadd : (δ + s1).val % M = u_s.val % M := by dsimp [δ]; rw [sub_add_cancel]
    rw [Fin.val_add, Nat.mod_mod_of_dvd _ hM_dvd_k, Nat.add_mod, hs1_val, Nat.mul_mod_left, add_zero, Nat.mod_mod] at hadd
    rw [hadd]; exact hu_modM
  have hM_mul_δ : (M : Fin k) * δ = 0 := by
    apply Fin.ext
    rw [Fin.val_mul, Fin.val_natCast, Fin.val_zero]
    obtain ⟨qδ, hqδ⟩ := Nat.dvd_of_mod_eq_zero hδ_mod2e
    have h1 : (M % k * δ.val) % k = (M * δ.val) % k := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h1, hqδ, show M * (2 ^ e * qδ) = k * qδ by dsimp [k]; ring, Nat.mul_mod_right]
  -- Define `countMid r` and `cWalk flip t`!
  let countMid (r : ℕ) : ℕ :=
    if r ≤ L4 then 0
    else if r ≤ 3 * L4 then r - L4
    else L2
  have hcm_sym : ∀ r, 1 ≤ r → r < L → countMid r + countMid (L - r) = L2 := by
    intro r hr1 hrL; dsimp [countMid]; split_ifs <;> omega
  have hcm_succ : ∀ r, r < L → countMid (r + 1) = countMid r + if L4 ≤ r ∧ r < 3 * L4 then 1 else 0 := by
    intro r hr; dsimp [countMid]; split_ifs <;> omega
  let cWalk (flip : Bool) (t : ℕ) : ℕ :=
    if flip then t - ((t / L) * L2 + countMid (t % L))
    else (t / L) * L2 + countMid (t % L)
  have hcWalk_le : ∀ t, (t / L) * L2 + countMid (t % L) ≤ t := by
    intro t
    have h1 : t = (t / L) * L + t % L := by rw [mul_comm]; exact (Nat.div_add_mod t L).symm
    have h2 : (t / L) * L2 ≤ (t / L) * L := Nat.mul_le_mul_left _ (by omega)
    have h3 : countMid (t % L) ≤ t % L := by dsimp [countMid]; split_ifs <;> omega
    omega
  have hcWalk_succ : ∀ flip t, cWalk flip (t + 1) = cWalk flip t +
      if ((L4 ≤ t % L ∧ t % L < 3 * L4) != flip) then 1 else 0 := by
    intro flip t
    have hbase : ((t + 1) / L) * L2 + countMid ((t + 1) % L) =
        ((t / L) * L2 + countMid (t % L)) + if L4 ≤ t % L ∧ t % L < 3 * L4 then 1 else 0 := by
      by_cases hwrap : t % L + 1 = L
      · have hdiv : (t + 1) / L = t / L + 1 := by
          have : t + 1 = L * (t / L + 1) := by
            have := Nat.div_add_mod t L; nlinarith
          rw [this, Nat.mul_div_cancel_left _ hL_pos]
        have hmod : (t + 1) % L = 0 := by
          have : t + 1 = L * (t / L + 1) := by have := Nat.div_add_mod t L; nlinarith
          rw [this, Nat.mul_mod_right]
        rw [hdiv, hmod]
        have hc0 : countMid 0 = 0 := by simp [countMid]
        have hct : countMid (t % L) = L2 := by dsimp [countMid]; split_ifs <;> omega
        rw [hc0, hct, if_neg (by omega)]; ring
      · have hlt : t % L + 1 < L := by have := Nat.mod_lt t hL_pos; omega
        have hdiv : (t + 1) / L = t / L := by
          have h1 : t + 1 = L * (t / L) + (t % L + 1) := by have := Nat.div_add_mod t L; omega
          conv_lhs => rw [h1, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hlt, add_zero]
        have hmod : (t + 1) % L = t % L + 1 := by
          have h1 : t + 1 = L * (t / L) + (t % L + 1) := by have := Nat.div_add_mod t L; omega
          conv_lhs => rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        rw [hdiv, hmod, hcm_succ (t % L) (Nat.mod_lt _ hL_pos)]; omega
    cases flip
    · dsimp [cWalk]; simpa using hbase
    · dsimp [cWalk]; have h1 := hcWalk_le t; have h2 := hcWalk_le (t + 1)
      by_cases hm : L4 ≤ t % L ∧ t % L < 3 * L4
      · have hd : decide (L4 ≤ t % L ∧ t % L < 3 * L4) = true := decide_eq_true hm
        rw [hd]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [if_pos hm] at hbase; omega
      · have hd : decide (L4 ≤ t % L ∧ t % L < 3 * L4) = false := decide_eq_false hm
        rw [hd]; simp only [Bool.false_bne, ↓reduceIte]
        rw [if_neg hm] at hbase; omega
  have hcWalk_sym : ∀ flip t1 t2, t1 < N → t2 < N → (t1 + t2) % L = 0 →
      (t1 % L = 0 ∧ t2 % L = 0 ∧ cWalk flip t1 + cWalk flip t2 = L2 * (t1 / L + t2 / L)) ∨
      (1 ≤ t1 % L ∧ t1 % L + t2 % L = L ∧ cWalk flip t1 + cWalk flip t2 = L2 * (t1 / L + t2 / L + 1)) := by
    intro flip t1 t2 ht1 ht2 hmod0
    have h1 := Nat.mod_lt t1 hL_pos; have h2 := Nat.mod_lt t2 hL_pos
    have hr_cases : (t1 % L = 0 ∧ t2 % L = 0) ∨ (1 ≤ t1 % L ∧ t1 % L + t2 % L = L) := by
      have hsum_m : (t1 % L + t2 % L) % L = 0 := by rwa [← Nat.add_mod]
      by_cases h0 : t1 % L = 0
      · left; refine ⟨h0, ?_⟩; rw [h0, zero_add, Nat.mod_eq_of_lt h2] at hsum_m; exact hsum_m
      · right; refine ⟨by omega, ?_⟩
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum_m
        have hq0 : q ≠ 0 := by intro hz; subst hz; simp at hq; omega
        have hq2 : q < 2 := by
          by_contra hge
          have : 2 * L ≤ L * q := by rw [mul_comm L q]; exact Nat.mul_le_mul_right L (by omega : 2 ≤ q)
          omega
        have : q = 1 := by omega
        rw [this, mul_one] at hq; exact hq
    rcases hr_cases with ⟨hr1, hr2⟩ | ⟨hr1, hrsum⟩
    · left; refine ⟨hr1, hr2, ?_⟩
      have hc0 : countMid 0 = 0 := by simp [countMid]
      have ht1e : t1 = (t1 / L) * L := by have := Nat.div_add_mod t1 L; rw [hr1, add_zero] at this; linarith
      have ht2e : t2 = (t2 / L) * L := by have := Nat.div_add_mod t2 L; rw [hr2, add_zero] at this; linarith
      have hL_2L2 : L = 2 * L2 := by omega
      cases flip <;> dsimp [cWalk] <;> rw [hr1, hr2, hc0, add_zero, add_zero]
      · ring
      · have h1' : t1 = 2 * ((t1 / L) * L2) := by
          calc t1 = (t1 / L) * L := ht1e
            _ = (t1 / L) * (2 * L2) := by rw [hL_2L2]
            _ = 2 * ((t1 / L) * L2) := by ring
        have h2' : t2 = 2 * ((t2 / L) * L2) := by
          calc t2 = (t2 / L) * L := ht2e
            _ = (t2 / L) * (2 * L2) := by rw [hL_2L2]
            _ = 2 * ((t2 / L) * L2) := by ring
        have hsub1 : t1 - (t1 / L) * L2 = (t1 / L) * L2 := by omega
        have hsub2 : t2 - (t2 / L) * L2 = (t2 / L) * L2 := by omega
        rw [hsub1, hsub2]; ring
    · right; refine ⟨hr1, hrsum, ?_⟩
      have hcm := hcm_sym (t1 % L) hr1 h1
      have hr2_eq : t2 % L = L - t1 % L := by omega
      have ht1e : t1 = (t1 / L) * L + t1 % L := by rw [mul_comm]; exact (Nat.div_add_mod t1 L).symm
      have ht2e : t2 = (t2 / L) * L + t2 % L := by rw [mul_comm]; exact (Nat.div_add_mod t2 L).symm
      have hL_2L2 : L = 2 * L2 := by omega
      have hsum_c : ((t1 / L) * L2 + countMid (t1 % L)) + ((t2 / L) * L2 + countMid (t2 % L)) =
          L2 * (t1 / L + t2 / L + 1) := by
        calc _ = (t1 / L + t2 / L) * L2 + (countMid (t1 % L) + countMid (L - t1 % L)) := by rw [hr2_eq]; ring
          _ = (t1 / L + t2 / L) * L2 + L2 := by rw [hcm]
          _ = L2 * (t1 / L + t2 / L + 1) := by ring
      cases flip <;> dsimp [cWalk]
      · exact hsum_c
      · have hle1 := hcWalk_le t1; have hle2 := hcWalk_le t2
        have ht_sum : t1 + t2 = 2 * (L2 * (t1 / L + t2 / L + 1)) := by
          calc t1 + t2 = ((t1 / L) * L + t1 % L) + ((t2 / L) * L + t2 % L) := by rw [← ht1e, ← ht2e]
            _ = (t1 / L + t2 / L) * L + (t1 % L + t2 % L) := by ring
            _ = (t1 / L + t2 / L + 1) * L := by rw [hrsum]; ring
            _ = 2 * (L2 * (t1 / L + t2 / L + 1)) := by rw [hL_2L2]; ring
        omega
  -- Define the closed-form walk `Xwalk flip t = t * s1 + cWalk flip t * δ`!
  let Xwalk (flip : Bool) (t : ℕ) : Fin k := (t : Fin k) * s1 + (cWalk flip t : Fin k) * δ
  have hX_step : ∀ flip t, Xwalk flip (t + 1) - Xwalk flip t =
      if ((L4 ≤ t % L ∧ t % L < 3 * L4) != flip) then u_s else s1 := by
    intro flip t; dsimp [Xwalk]
    rw [hcWalk_succ flip t]
    split_ifs <;> (dsimp [δ]; push_cast; ring)
  have hX_mod2e : ∀ flip t, (Xwalk flip t).val % (2 ^ e) = (t * s1.val) % (2 ^ e) := by
    intro flip t
    have h2e_k : 2 ^ e ∣ k := ⟨M, rfl⟩
    dsimp [Xwalk]
    rw [Fin.val_add, Nat.mod_mod_of_dvd _ h2e_k, Nat.add_mod]
    have h1 : ((cWalk flip t : Fin k) * δ).val % (2 ^ e) = 0 := by
      rw [Fin.val_mul, Nat.mod_mod_of_dvd _ h2e_k, Nat.mul_mod, hδ_mod2e]; simp
    have h2 : ((t : Fin k) * s1).val % (2 ^ e) = (t * s1.val) % (2 ^ e) := by
      rw [Fin.val_mul, Fin.val_natCast, Nat.mod_mod_of_dvd _ h2e_k, Nat.mul_mod,
          Nat.mod_mod_of_dvd _ h2e_k, ← Nat.mul_mod]
    rw [h1, h2, add_zero, Nat.mod_mod]
  have hX_modM : ∀ flip t, (Xwalk flip t).val % M = (cWalk flip t * δ.val) % M := by
    intro flip t
    have hM_k : M ∣ k := ⟨2 ^ e, by dsimp [k]; ring⟩
    dsimp [Xwalk]
    rw [Fin.val_add, Nat.mod_mod_of_dvd _ hM_k, Nat.add_mod]
    have h1 : ((t : Fin k) * s1).val % M = 0 := by
      rw [Fin.val_mul, hs1_val, Nat.mod_mod_of_dvd _ hM_k, Nat.mul_mod, Nat.mul_mod_left]; simp
    have h2 : ((cWalk flip t : Fin k) * δ).val % M = (cWalk flip t * δ.val) % M := by
      rw [Fin.val_mul, Fin.val_natCast, Nat.mod_mod_of_dvd _ hM_k, Nat.mul_mod,
          Nat.mod_mod_of_dvd _ hM_k, ← Nat.mul_mod]
    rw [h1, h2, zero_add, Nat.mod_mod]
  have hcop_2e_s1 : Nat.Coprime (2 ^ e) s1.val :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  have hcop_L_s1 : Nat.Coprime L s1.val :=
    Nat.Coprime.pow_left (e - 1) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  have hcop_M_L2 : Nat.Coprime M L2 :=
    Nat.Coprime.pow_right (e - 2) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
  have hcop_M_δ : Nat.Coprime M δ.val := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
    rcases hδ_modM with h | h
    · rw [h]; exact Nat.gcd_one_left M
    · rw [h]; exact (coprime_sub_self_q (by omega) (Nat.coprime_one_left M)).gcd_eq_one
  -- Helper: `Xwalk flip t.val % N` is injective on `t < N`!
  have hX_modN_inj : ∀ flip t1 t2, t1 < N → t2 < N →
      (Xwalk flip t1).val % N = (Xwalk flip t2).val % N → t1 = t2 := by
    intro flip t1 t2 ht1 ht2 hmodN
    have hL_N : L ∣ N := ⟨M, rfl⟩
    have hM_N : M ∣ N := ⟨L, by dsimp [N]; ring⟩
    -- Mod `L`: `t1 * s1 ≡ t2 * s1 (mod L)` => `t1 % L = t2 % L`!
    have hr_eq : t1 % L = t2 % L := by
      have hm := congrArg (· % L) hmodN
      rw [Nat.mod_mod_of_dvd _ hL_N, Nat.mod_mod_of_dvd _ hL_N] at hm
      have h1 : ∀ t, (Xwalk flip t).val % L = (t * s1.val) % L := fun t => by
        have := congrArg (· % L) (hX_mod2e flip t)
        rw [Nat.mod_mod_of_dvd _ ⟨2, by rw [mul_comm]; exact h2e_eq⟩,
            Nat.mod_mod_of_dvd _ ⟨2, by rw [mul_comm]; exact h2e_eq⟩] at this; exact this
      rw [h1, h1] at hm
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hadd : (t2 % L - t1 % L) * s1.val + (t1 % L) * s1.val = (t2 % L) * s1.val := by zify [le_of_lt hlt]; ring
        have h12 : ((t1 % L) * s1.val) % L = ((t2 % L) * s1.val) % L := by
          simpa [Nat.mul_mod, Nat.mod_mod] using hm
        have hmod0 : ((t2 % L - t1 % L) * s1.val) % L = 0 :=
          mod_eq_zero_of_add_mod_eq hL_pos (by rw [hadd, ← h12])
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (hcop_L_s1.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hmod0))
        have := Nat.mod_lt t2 hL_pos; omega
      · have hadd : (t1 % L - t2 % L) * s1.val + (t2 % L) * s1.val = (t1 % L) * s1.val := by zify [le_of_lt hgt]; ring
        have h12 : ((t2 % L) * s1.val) % L = ((t1 % L) * s1.val) % L := by
          simpa [Nat.mul_mod, Nat.mod_mod] using hm.symm
        have hmod0 : ((t1 % L - t2 % L) * s1.val) % L = 0 :=
          mod_eq_zero_of_add_mod_eq hL_pos (by rw [hadd, ← h12])
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) (hcop_L_s1.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hmod0))
        have := Nat.mod_lt t1 hL_pos; omega
    -- Mod `M`: `cWalk flip t1 ≡ cWalk flip t2 (mod M)` => `t1 / L = t2 / L`!
    have hq_eq : t1 / L = t2 / L := by
      have hm := congrArg (· % M) hmodN
      rw [Nat.mod_mod_of_dvd _ hM_N, Nat.mod_mod_of_dvd _ hM_N, hX_modM, hX_modM] at hm
      have hq1_lt : t1 / L < M := Nat.div_lt_of_lt_mul (by dsimp [N] at ht1; linarith)
      have hq2_lt : t2 / L < M := Nat.div_lt_of_lt_mul (by dsimp [N] at ht2; linarith)
      have hc_diff : ∀ a b, a < b → b < M →
          cWalk flip (b * L + t1 % L) = cWalk flip (a * L + t1 % L) + (b - a) * L2 := by
        intro a b hab _
        have hr_lt := Nat.mod_lt t1 hL_pos
        have hd : ∀ q, (q * L + t1 % L) / L = q := fun q => by
          rw [mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hr_lt, add_zero]
        have hm' : ∀ q, (q * L + t1 % L) % L = t1 % L := fun q => by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        cases flip <;> dsimp [cWalk] <;> rw [hd a, hd b, hm' a, hm' b]
        · zify [le_of_lt hab]; ring
        · have hle1 := hcWalk_le (a * L + t1 % L); have hle2 := hcWalk_le (b * L + t1 % L)
          rw [hd a, hm' a] at hle1; rw [hd b, hm' b] at hle2
          zify [hle1, hle2, le_of_lt hab]; rw [show (L : ℤ) = 2 * (L2 : ℤ) by exact_mod_cast (show L = 2 * L2 by omega)]; ring
      have ht1e : t1 = (t1 / L) * L + t1 % L := by rw [mul_comm]; exact (Nat.div_add_mod t1 L).symm
      have ht2e : t2 = (t2 / L) * L + t1 % L := by rw [hr_eq, mul_comm]; exact (Nat.div_add_mod t2 L).symm
      set q1 := t1 / L; set q2 := t2 / L
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hc := hc_diff q1 q2 hlt hq2_lt
        rw [← ht1e, ← ht2e] at hc
        have hmod0 : (((q2 - q1) * L2) * δ.val) % M = 0 := by
          have hadd : ((q2 - q1) * L2) * δ.val + cWalk flip t1 * δ.val = cWalk flip t2 * δ.val := by
            rw [hc]; ring
          exact mod_eq_zero_of_add_mod_eq hM_pos (by rw [hadd, ← hm])
        have hd1 : M ∣ (q2 - q1) * L2 := hcop_M_δ.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hmod0)
        have hd2 : M ∣ (q2 - q1) := hcop_M_L2.dvd_of_dvd_mul_right hd1
        have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd2
        have hsub := Nat.sub_le q2 q1; dsimp [q2] at hsub; omega
      · have hc := hc_diff q2 q1 hgt hq1_lt
        rw [← ht1e, ← ht2e] at hc
        have hmod0 : (((q1 - q2) * L2) * δ.val) % M = 0 := by
          have hadd : ((q1 - q2) * L2) * δ.val + cWalk flip t2 * δ.val = cWalk flip t1 * δ.val := by
            rw [hc]; ring
          exact mod_eq_zero_of_add_mod_eq hM_pos (by rw [hadd, hm])
        have hd1 : M ∣ (q1 - q2) * L2 := hcop_M_δ.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hmod0)
        have hd2 : M ∣ (q1 - q2) := hcop_M_L2.dvd_of_dvd_mul_right hd1
        have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hd2
        have hsub := Nat.sub_le q1 q2; dsimp [q1] at hsub; omega
    have h1 := Nat.div_add_mod t1 L; have h2 := Nat.div_add_mod t2 L
    rw [← h1, ← h2, hq_eq, hr_eq]
  -- Construct `Wflip flip : EvenWalk k`!
  let Wflip (flip : Bool) : EvenWalk k := {
    X := Xwalk flip
    hX0 := by
      dsimp [Xwalk, cWalk, countMid]
      cases flip <;> simp
    hXN := by
      rw [hk_div2]; dsimp [Xwalk]
      have hcN : cWalk flip N = M * L2 := by
        have hdiv : N / L = M := by dsimp [N]; exact Nat.mul_div_cancel_left M hL_pos
        have hmod : N % L = 0 := by dsimp [N]; exact Nat.mul_mod_right L M
        have hc0 : countMid 0 = 0 := by simp [countMid]
        cases flip <;> dsimp [cWalk] <;> rw [hdiv, hmod, hc0, add_zero]
        · have : N = 2 * (M * L2) := by dsimp [N]; rw [show L = 2 * L2 by omega]; ring
          omega
      have hML2_δ : ((M * L2 : ℕ) : Fin k) * δ = 0 := by
        rw [Nat.cast_mul, mul_comm (M : Fin k), mul_assoc, hM_mul_δ, mul_zero]
      rw [hcN, hML2_δ, add_zero]
      apply Fin.ext
      rw [Fin.val_mul, Fin.val_natCast, hs1_val, Nat.mod_eq_of_lt (by omega : N < k)]
      have heq : N * (j * M) = k * ((j * M) / 2) + N := by
        have hjM : 2 * ((j * M) / 2) + 1 = j * M := by
          have : (j * M) % 2 = 1 := by rw [Nat.mul_mod, hj_odd, hM_odd]
          omega
        calc N * (j * M) = N * (2 * ((j * M) / 2) + 1) := by rw [hjM]
          _ = (2 * N) * ((j * M) / 2) + N := by ring
          _ = k * ((j * M) / 2) + N := by rw [← hk_eq]
      have h1 : (N * (j * M)) % k = N := by rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : N < k)]
      simpa [Nat.mul_mod] using h1
    hstep_odd := by
      intro t _; rw [hX_step]; split_ifs <;> assumption
    htrans := by
      intro t1 ht1 t2 ht2 h1p h2p hsum
      rw [hk_div2] at ht1 ht2
      -- 1. Mod `2^e`: `2^e ∣ (t1 + t2)`!
      have h2e_dvd : 2 ^ e ∣ (t1 + t2) := by
        have h2e_k : 2 ^ e ∣ k := ⟨M, rfl⟩
        have hm0 : ((Xwalk flip t1).val + (Xwalk flip t2).val) % (2 ^ e) = 0 := by
          have : (Xwalk flip t1 + Xwalk flip t2).val % (2 ^ e) = 0 := by rw [hsum]; simp
          rw [Fin.val_add, Nat.mod_mod_of_dvd _ h2e_k] at this; exact this
        rw [Nat.add_mod, hX_mod2e, hX_mod2e, ← Nat.add_mod, ← add_mul] at hm0
        exact hcop_2e_s1.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hm0)
      -- 2. Mod `M`: `M ∣ (cWalk flip t1 + cWalk flip t2)`!
      have hM_dvd : M ∣ (cWalk flip t1 + cWalk flip t2) := by
        have hM_k : M ∣ k := ⟨2 ^ e, by dsimp [k]; ring⟩
        have hm0 : ((Xwalk flip t1).val + (Xwalk flip t2).val) % M = 0 := by
          have : (Xwalk flip t1 + Xwalk flip t2).val % M = 0 := by rw [hsum]; simp
          rw [Fin.val_add, Nat.mod_mod_of_dvd _ hM_k] at this; exact this
        rw [Nat.add_mod, hX_modM, hX_modM, ← Nat.add_mod, ← add_mul] at hm0
        exact hcop_M_δ.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hm0)
      -- 3. `2^e = 2 * L ∣ (t1 + t2)` gives `(t1 + t2) % L = 0`, apply `hcWalk_sym`!
      have hL_mod : (t1 + t2) % L = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_trans ⟨2, by rw [mul_comm]; exact h2e_eq⟩ h2e_dvd)
      have hq1_lt : t1 / L < M := Nat.div_lt_of_lt_mul (by dsimp [N] at ht1; linarith)
      have hq2_lt : t2 / L < M := Nat.div_lt_of_lt_mul (by dsimp [N] at ht2; linarith)
      have hd1 := Nat.div_add_mod t1 L; have hd2 := Nat.div_add_mod t2 L
      rcases hcWalk_sym flip t1 t2 ht1 ht2 hL_mod with ⟨hr1, hr2, hc⟩ | ⟨hr1, hrsum, hc⟩
      · rw [hc] at hM_dvd
        have hq_dvd : M ∣ (t1 / L + t2 / L) := hcop_M_L2.dvd_of_dvd_mul_left hM_dvd
        have hq_pos : 0 < t1 / L + t2 / L := by
          by_contra h0
          have hsum0 : t1 / L + t2 / L = 0 := Nat.eq_zero_of_not_pos h0
          have hz : t1 / L = 0 := (Nat.add_eq_zero.mp hsum0).1
          rw [hz, hr1, mul_zero, add_zero] at hd1; omega
        have hq_eqM : t1 / L + t2 / L = M := by
          obtain ⟨q, hq⟩ := hq_dvd
          have hq0 : q ≠ 0 := by intro hz; subst hz; rw [mul_zero] at hq; exact ne_of_gt hq_pos hq
          have hq2 : q < 2 := by
            by_contra hge
            have : 2 * M ≤ M * q := by rw [mul_comm M q]; exact Nat.mul_le_mul_right M (by omega : 2 ≤ q)
            omega
          have : q = 1 := by omega
          rw [this, mul_one] at hq; exact hq
        have hsum_eq : t1 + t2 = L * M := by
          calc t1 + t2 = (L * (t1 / L) + t1 % L) + (L * (t2 / L) + t2 % L) := by rw [hd1, hd2]
            _ = L * (t1 / L + t2 / L) := by rw [hr1, hr2]; ring
            _ = L * M := by rw [hq_eqM]
        rw [hsum_eq, h2e_eq, mul_comm 2 L] at h2e_dvd
        have h2M : 2 ∣ M := (mul_dvd_mul_iff_left (by omega : L ≠ 0)).mp h2e_dvd
        omega
      · rw [hc] at hM_dvd
        have hq_dvd : M ∣ (t1 / L + t2 / L + 1) := hcop_M_L2.dvd_of_dvd_mul_left hM_dvd
        have hq_eqM : t1 / L + t2 / L + 1 = M := by
          obtain ⟨q, hq⟩ := hq_dvd
          have hq0 : q ≠ 0 := by intro hz; subst hz; simp at hq
          have hq2 : q < 2 := by
            by_contra hge
            have : 2 * M ≤ M * q := by rw [mul_comm M q]; exact Nat.mul_le_mul_right M (by omega : 2 ≤ q)
            omega
          have : q = 1 := by omega
          rw [this, mul_one] at hq; exact hq
        have hsum_eq : t1 + t2 = L * M := by
          calc t1 + t2 = (L * (t1 / L) + t1 % L) + (L * (t2 / L) + t2 % L) := by rw [hd1, hd2]
            _ = L * (t1 / L + t2 / L) + (t1 % L + t2 % L) := by ring
            _ = L * (t1 / L + t2 / L + 1) := by rw [hrsum]; ring
            _ = L * M := by rw [hq_eqM]
        rw [hsum_eq, h2e_eq, mul_comm 2 L] at h2e_dvd
        have h2M : 2 ∣ M := (mul_dvd_mul_iff_left (by omega : L ≠ 0)).mp h2e_dvd
        omega
    hX_ne0 := by
      intro t ht htp h0
      rw [hk_div2] at ht
      have ht0 : t = 0 := hX_modN_inj flip t 0 ht hN_pos (by
        have h00 : Xwalk flip 0 = 0 := by dsimp [Xwalk, cWalk, countMid]; cases flip <;> simp
        rw [h0, h00])
      omega
    hX_neN := by
      intro t ht htp hN
      rw [hk_div2] at ht hN
      have ht0 : t = 0 := hX_modN_inj flip t 0 ht hN_pos (by
        have h00 : Xwalk flip 0 = 0 := by dsimp [Xwalk, cWalk, countMid]; cases flip <;> simp
        rw [hN, h00, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : N < k), Nat.mod_self, Fin.val_zero, Nat.zero_mod])
      omega
    hX_inj := by
      intro t1 ht1 t2 ht2 heq
      change t1 < k / 2 at ht1; change t2 < k / 2 at ht2
      rw [hk_div2] at ht1 ht2
      exact hX_modN_inj flip t1 t2 ht1 ht2 (by rw [heq])
  }
  -- Assemble `W : Fin 2 → EvenWalk k` (`0 ↦ Wflip false`, `1 ↦ Wflip true`)!
  let W : Fin 2 → EvenWalk k := fun idx => Wflip (idx.val == 1)
  refine ⟨2, W, by rw [hcard4], ?_, ?_⟩
  · intro idx t
    dsimp [W, Wflip]; rw [hX_step]
    split_ifs <;> simp
  · intro p1 p2 heq
    rcases p1 with ⟨idx1, t1, b1⟩; rcases p2 with ⟨idx2, t2, b2⟩
    have ht1 : t1.val < N := hk_div2 ▸ t1.isLt
    have ht2 : t2.val < N := hk_div2 ▸ t2.isLt
    let f1 : Bool := idx1.val == 1
    let f2 : Bool := idx2.val == 1
    have hst1 : (W idx1).X (t1.val + 1) - (W idx1).X t1.val =
        if ((L4 ≤ t1.val % L ∧ t1.val % L < 3 * L4) != f1) then u_s else s1 := hX_step f1 t1.val
    have hst2 : (W idx2).X (t2.val + 1) - (W idx2).X t2.val =
        if ((L4 ≤ t2.val % L ∧ t2.val % L < 3 * L4) != f2) then u_s else s1 := hX_step f2 t2.val
    have hsnd := congrArg Prod.snd heq
    have hfst := congrArg Prod.fst heq
    dsimp only at hsnd hfst
    -- Step 1: From `hsnd`, `b1 = b2` AND the step (`u_s` vs `s1`) is the SAME!
    have hb : b1 = b2 := by
      cases b1 <;> cases b2
      · rfl
      · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, hst1, hst2] at hsnd
        split_ifs at hsnd
        · exact hu_ne_neg hsnd
        · exact hne_s1_u.2.2.1 hsnd.symm
        · exact hne_s1_u.2.1 hsnd
        · exact hs1_ne_neg hsnd
      · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, hst1, hst2] at hsnd
        split_ifs at hsnd
        · exact hu_ne_neg hsnd.symm
        · exact hne_s1_u.2.1 hsnd.symm
        · exact hne_s1_u.2.2.1 hsnd
        · exact hs1_ne_neg hsnd.symm
      · rfl
    subst hb
    have hstep_eq : (W idx1).X (t1.val + 1) - (W idx1).X t1.val = (W idx2).X (t2.val + 1) - (W idx2).X t2.val := by
      cases b1
      · simpa using hsnd
      · exact neg_inj.mp (by simpa using hsnd)
    have hcond_eq : ((L4 ≤ t1.val % L ∧ t1.val % L < 3 * L4) != f1) =
        ((L4 ≤ t2.val % L ∧ t2.val % L < 3 * L4) != f2) := by
      rw [hst1, hst2] at hstep_eq
      by_cases c1 : ((L4 ≤ t1.val % L ∧ t1.val % L < 3 * L4) != f1) = true <;>
        by_cases c2 : ((L4 ≤ t2.val % L ∧ t2.val % L < 3 * L4) != f2) = true
      · rw [c1, c2]
      · exfalso; rw [if_pos c1, if_neg c2] at hstep_eq; exact hne_s1_u.1 hstep_eq.symm
      · exfalso; rw [if_neg c1, if_pos c2] at hstep_eq; exact hne_s1_u.1 hstep_eq
      · rw [Bool.eq_false_iff.mpr c1, Bool.eq_false_iff.mpr c2]
    -- Step 2: From `hfst`, `(Xwalk f1 t1).val % N = (Xwalk f2 t2).val % N`!
    have hX_eq_modN : (Xwalk f1 t1.val).val % N = (Xwalk f2 t2.val).val % N := by
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte] at hfst
        rw [← hk_div2]; simpa [W, Wflip, f1, f2] using hfst
      · simp only [↓reduceIte] at hfst
        have h1 : (Xwalk f1 (t1.val + 1)).val % N = (Xwalk f2 (t2.val + 1)).val % N := by
          rw [← hk_div2]; simpa [W, Wflip, f1, f2] using hfst
        have hstep_f : Xwalk f1 (t1.val + 1) = Xwalk f1 t1.val + ((W idx1).X (t1.val + 1) - (W idx1).X t1.val) := by
          dsimp [W, Wflip, f1]; abel
        have hstep_f2 : Xwalk f2 (t2.val + 1) = Xwalk f2 t2.val + ((W idx2).X (t2.val + 1) - (W idx2).X t2.val) := by
          dsimp [W, Wflip, f2]; abel
        rw [hstep_f, hstep_f2, hstep_eq] at h1
        have hmodN : ∀ a b : Fin k, (a + b).val % N = (a.val % N + b.val % N) % N := fun a b => by
          rw [Fin.val_add, Nat.mod_mod_of_dvd _ ⟨2, by rw [mul_comm]; exact hk_eq⟩, Nat.add_mod]
        rw [hmodN (Xwalk f1 t1.val), hmodN (Xwalk f2 t2.val)] at h1
        exact mod_eq_of_add_mod_eq hN_pos h1
    -- Step 3: Reduce `hX_eq_modN` mod `L` to get `t1.val % L = t2.val % L` -> hence `f1 = f2` -> hence `idx1 = idx2` -> hence `t1 = t2`!
    have hr_eq : t1.val % L = t2.val % L := by
      have hm := congrArg (· % L) hX_eq_modN
      have hL_N : L ∣ N := ⟨M, rfl⟩
      rw [Nat.mod_mod_of_dvd _ hL_N, Nat.mod_mod_of_dvd _ hL_N] at hm
      have h1 : ∀ f t, (Xwalk f t).val % L = (t * s1.val) % L := fun f t => by
        have := congrArg (· % L) (hX_mod2e f t)
        rw [Nat.mod_mod_of_dvd _ ⟨2, by rw [mul_comm]; exact h2e_eq⟩,
            Nat.mod_mod_of_dvd _ ⟨2, by rw [mul_comm]; exact h2e_eq⟩] at this; exact this
      rw [h1, h1] at hm
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hadd : (t2.val % L - t1.val % L) * s1.val + (t1.val % L) * s1.val = (t2.val % L) * s1.val := by zify [le_of_lt hlt]; ring
        have h12 : ((t1.val % L) * s1.val) % L = ((t2.val % L) * s1.val) % L := by
          simpa [Nat.mul_mod, Nat.mod_mod] using hm
        have hmod0 : ((t2.val % L - t1.val % L) * s1.val) % L = 0 :=
          mod_eq_zero_of_add_mod_eq hL_pos (by rw [hadd, ← h12])
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (hcop_L_s1.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hmod0))
        have := Nat.mod_lt t2.val hL_pos; omega
      · have hadd : (t1.val % L - t2.val % L) * s1.val + (t2.val % L) * s1.val = (t1.val % L) * s1.val := by zify [le_of_lt hgt]; ring
        have h12 : ((t2.val % L) * s1.val) % L = ((t1.val % L) * s1.val) % L := by
          simpa [Nat.mul_mod, Nat.mod_mod] using hm.symm
        have hmod0 : ((t1.val % L - t2.val % L) * s1.val) % L = 0 :=
          mod_eq_zero_of_add_mod_eq hL_pos (by rw [hadd, ← h12])
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) (hcop_L_s1.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hmod0))
        have := Nat.mod_lt t1.val hL_pos; omega
    have hf_eq : f1 = f2 := by
      rw [hr_eq] at hcond_eq
      exact (by decide : ∀ a b c : Bool, (a != b) = (a != c) → b = c) _ f1 f2 hcond_eq
    have hidx_eq : idx1 = idx2 := by
      apply Fin.ext; dsimp [f1, f2] at hf_eq
      have h1 := idx1.isLt; have h2 := idx2.isLt
      have h1c : idx1.val = 0 ∨ idx1.val = 1 := by omega
      have h2c : idx2.val = 0 ∨ idx2.val = 1 := by omega
      rcases h1c with h10 | h11 <;> rcases h2c with h20 | h21
      · omega
      · exfalso; rw [h10, h21] at hf_eq; simp at hf_eq
      · exfalso; rw [h11, h20] at hf_eq; simp at hf_eq
      · omega
    subst hidx_eq
    have ht_eq : t1 = t2 := Fin.ext (hX_modN_inj f1 t1.val t2.val ht1 ht2 hX_eq_modN)
    exact Prod.ext rfl (Prod.ext ht_eq rfl)

/-! ### Main decomposition theorem for ALL even `k ≥ 17`, `¬(6 ∣ k)` -/

private def keepRowEven (k : ℕ) [NeZero k] (s : Fin k) : Prop :=
  s.val % 2 = 0 ∨ s = 1 ∨ s = -1 ∨ (k % 4 = 2 ∧ s.val = k / 2)

private noncomputable def targetEven (k : ℕ) [NeZero k] : Finset (Fin k) :=
  letI : DecidablePred (keepRowEven k) := Classical.decPred _
  Finset.univ.filter (fun s : Fin k => ¬ keepRowEven k s)

private lemma targetEven_card {k : ℕ} [NeZero k] (hk : 17 ≤ k) (heven : k % 2 = 0) :
    (targetEven k).card = 2 * (k / 4 - 1) := by
  letI : DecidablePred (keepRowEven k) := Classical.decPred _
  have h1val : (1 : Fin k).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hm1val : (-1 : Fin k).val = k - 1 := by rw [fin_val_neg_of_ne_zero (1 : Fin k) (by omega), h1val]
  -- Count elements of `targetEven k` directly by matching `Finset.Ioo 1 (k - 1)` of odd values ≠ `k / 2`!
  let odds : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun s => s.val % 2 = 1)
  have hodds_card : odds.card = k / 2 := by
    have heq : odds = (Finset.range (k / 2)).image (fun i => ((2 * i + 1 : ℕ) : Fin k)) := by
      ext s; simp only [odds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hs; refine ⟨s.val / 2, by omega, Fin.ext ?_⟩
        rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
      · rintro ⟨i, hi, rfl⟩; rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 2 * i + 1 < k)]; omega
    rw [heq, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb h
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have hv := congrArg Fin.val h
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 2 * a + 1 < k),
      Nat.mod_eq_of_lt (by omega : 2 * b + 1 < k)] at hv
    omega
  by_cases h4 : k % 4 = 2
  · have hsub : ({(1 : Fin k), -1, ((k / 2 : ℕ) : Fin k)} : Finset (Fin k)) ⊆ odds := by
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      simp only [odds, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hs with rfl | rfl | rfl
      · rw [h1val]
      · rw [hm1val]; omega
      · rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega : k / 2 < k)]; omega
    have hEq : targetEven k = odds \ {(1 : Fin k), -1, ((k / 2 : ℕ) : Fin k)} := by
      ext s
      simp only [targetEven, odds, keepRowEven, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, not_and]
      have hNval : ((k / 2 : ℕ) : Fin k).val = k / 2 := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      constructor
      · rintro ⟨hodd, hne1, hnem1, hneN⟩
        exact ⟨by omega, hne1, hnem1, fun h => hneN h4 (by rw [h, hNval])⟩
      · rintro ⟨hodd, hne1, hnem1, hneN⟩
        exact ⟨by omega, hne1, hnem1, fun _ hv => hneN (Fin.ext (hv.trans hNval.symm))⟩
    have hcard3 : ({(1 : Fin k), -1, ((k / 2 : ℕ) : Fin k)} : Finset (Fin k)).card = 3 := by
      have hNval : ((k / 2 : ℕ) : Fin k).val = k / 2 := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have a1 : (1 : Fin k) ≠ -1 := fun h => by have := congrArg Fin.val h; omega
      have a2 : (1 : Fin k) ≠ ((k / 2 : ℕ) : Fin k) := fun h => by have := congrArg Fin.val h; omega
      have a3 : (-1 : Fin k) ≠ ((k / 2 : ℕ) : Fin k) := fun h => by have := congrArg Fin.val h; omega
      simp [Finset.card_insert_of_notMem, a1, a2, a3]
    rw [hEq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hodds_card, hcard3]; omega
  · have hsub : ({(1 : Fin k), -1} : Finset (Fin k)) ⊆ odds := by
      intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      simp only [odds, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hs with rfl | rfl
      · rw [h1val]
      · rw [hm1val]; omega
    have hEq : targetEven k = odds \ {(1 : Fin k), -1} := by
      ext s
      simp only [targetEven, odds, keepRowEven, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, not_and]
      constructor
      · rintro ⟨hodd, hne1, hnem1, _⟩
        exact ⟨by omega, hne1, hnem1⟩
      · rintro ⟨hodd, hne1, hnem1⟩
        exact ⟨by omega, hne1, hnem1, fun h => absurd h h4⟩
    have hcard2 : ({(1 : Fin k), -1} : Finset (Fin k)).card = 2 := by
      apply Finset.card_pair; intro h; have := congrArg Fin.val h; omega
    rw [hEq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hodds_card, hcard2]; omega

set_option maxHeartbeats 1200000 in
private lemma evenDecomp_target (k : ℕ) [NeZero k] (hk : 17 ≤ k) (heven : k % 2 = 0) (h6 : ¬(6 ∣ k)) :
    EvenDecomp k (targetEven k) := by
  -- Helper: decompose any symmetric Finset of odd units mod `k`!
  have hdecomp_units : ∀ T : Finset (Fin k),
      (∀ s ∈ T, -s ∈ T) → (∀ s ∈ T, Nat.Coprime s.val k) → EvenDecomp k T := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro hsym hcop
      by_cases hne : T.Nonempty
      · obtain ⟨u, huT⟩ := hne
        have hnuT : -u ∈ T := hsym u huT
        have hpair_sub : ({u, -u} : Finset (Fin k)) ⊆ T := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hrem_ssub : T \ {u, -u} ⊂ T := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩
          have : u ∈ T \ {u, -u} := by rw [heq]; exact huT
          exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self u _)
        have hrem_sym : ∀ s ∈ T \ {u, -u}, -s ∈ T \ {u, -u} := by
          intro s hs
          rw [Finset.mem_sdiff] at hs ⊢
          refine ⟨hsym s hs.1, fun hmem => hs.2 ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with h | h
          · right; exact neg_eq_iff_eq_neg.mp h
          · left; exact neg_inj.mp h
        have hrem_dec := ih (T \ {u, -u}) hrem_ssub hrem_sym (fun s hs => hcop s (Finset.mem_sdiff.mp hs).1)
        have hpair_dec := EvenDecomp.unit heven (by omega) u (hcop u huT)
        have hun : {u, -u} ∪ (T \ {u, -u}) = T := Finset.union_sdiff_of_subset hpair_sub
        rw [← hun]
        exact EvenDecomp.union (by rw [Finset.disjoint_left]; intro x hx hxs; exact (Finset.mem_sdiff.mp hxs).2 hx) hpair_dec hrem_dec
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; exact EvenDecomp.empty k
  -- Factor `k = 2 ^ e * M` with `M` odd (`e = k.factorization 2`, `M = k / 2 ^ e`)!
  have hk_ne0 : k ≠ 0 := by omega
  let e := k.factorization 2
  let M := k / 2 ^ e
  have h2e_dvd : 2 ^ e ∣ k := Nat.ordProj_dvd k 2
  have hk_fac : k = 2 ^ e * M := (Nat.mul_div_cancel' h2e_dvd).symm
  have he1 : 1 ≤ e := by
    have h2dvd : 2 ∣ k := by omega
    have := Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hk_ne0 |>.mp h2dvd
    exact this
  have hM_odd : M % 2 = 1 := by
    have hnd : ¬(2 ∣ M) := by
      intro h2M
      have h1 : 2 ^ (e + 1) ∣ k := by
        obtain ⟨r, hr⟩ := h2M
        exact ⟨r, by rw [hk_fac, hr, pow_succ]; ring⟩
      have hle : e + 1 ≤ k.factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hk_ne0).mp h1
      omega
    omega
  have h3_ndvd_M : ¬(3 ∣ M) := by
    intro h3M
    apply h6
    have h2k : 2 ∣ k := by omega
    have h3k : 3 ∣ k := dvd_trans h3M ⟨2 ^ e, by rw [hk_fac, mul_comm]⟩
    exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2k h3k)
  -- `targetEven k` is symmetric (`s ∈ targetEven k → -s ∈ targetEven k`)!
  have htarget_sym : ∀ s ∈ targetEven k, -s ∈ targetEven k := by
    letI : DecidablePred (keepRowEven k) := Classical.decPred _
    intro s hs
    simp only [targetEven, keepRowEven, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and] at hs ⊢
    have hodd : s.val % 2 = 1 := by omega
    have hnv : (-s).val = k - s.val := fin_val_neg_of_ne_zero s (by omega)
    refine ⟨by omega, fun h => hs.2.2.1 (by rw [← neg_neg s, h]),
            fun h => hs.2.1 (neg_inj.mp h), fun h4 hval => hs.2.2.2 h4 (by omega)⟩
  -- Case 1: `M = 1` (`k = 2 ^ e`): every `s ∈ targetEven k` is odd, hence coprime to `k = 2 ^ e`!
  by_cases hM1 : M = 1
  · apply hdecomp_units (targetEven k) htarget_sym
    letI : DecidablePred (keepRowEven k) := Classical.decPred _
    intro s hs
    simp only [targetEven, keepRowEven, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hs
    have hk2e : k = 2 ^ e := by rw [hk_fac, hM1, mul_one]
    have hcop2e : Nat.Coprime s.val (2 ^ e) :=
      Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
    rwa [← hk2e] at hcop2e
  -- Case 2: `M ≥ 5` (since `M` odd, `M ≠ 1`, `¬(3 ∣ M)`)!
  have hM5 : 5 ≤ M := by
    by_contra hlt; interval_cases M <;> omega
  letI : NeZero M := ⟨by omega⟩
  letI : NeZero (2 ^ e * M) := ⟨by rw [← hk_fac]; omega⟩
  -- Transport `k = 2 ^ e * M`!
  suffices hmain : EvenDecomp (2 ^ e * M) (targetEven (2 ^ e * M)) by
    have hcast : ∀ {a b : ℕ} [NeZero a] [NeZero b], a = b → EvenDecomp b (targetEven b) → EvenDecomp a (targetEven a) := by
      intro a b _ _ hab; subst hab; exact id
    exact hcast hk_fac hmain
  have hkeq_even : (2 ^ e * M) % 2 = 0 := by rw [← hk_fac]; exact heven
  have hkeq_17 : 17 ≤ 2 ^ e * M := by rw [← hk_fac]; exact hk
  have htarget_sym' : ∀ s ∈ targetEven (2 ^ e * M), -s ∈ targetEven (2 ^ e * M) := by
    have hcast : ∀ {a b : ℕ} [NeZero a] [NeZero b], a = b →
        (∀ s ∈ targetEven a, -s ∈ targetEven a) → (∀ s ∈ targetEven b, -s ∈ targetEven b) := by
      intro a b _ _ hab; subst hab; exact id
    exact hcast hk_fac htarget_sym
  have hdecomp_units' : ∀ T : Finset (Fin (2 ^ e * M)),
      (∀ s ∈ T, -s ∈ T) → (∀ s ∈ T, Nat.Coprime s.val (2 ^ e * M)) → EvenDecomp (2 ^ e * M) T := by
    have hcast : ∀ {a b : ℕ} [NeZero a] [NeZero b], a = b →
        (∀ T : Finset (Fin a), (∀ s ∈ T, -s ∈ T) → (∀ s ∈ T, Nat.Coprime s.val a) → EvenDecomp a T) →
        (∀ T : Finset (Fin b), (∀ s ∈ T, -s ∈ T) → (∀ s ∈ T, Nat.Coprime s.val b) → EvenDecomp b T) := by
      intro a b _ _ hab; subst hab; exact id
    exact hcast hk_fac hdecomp_units
  -- Part 1: Lift `StepDecomp M (S2_set M)` via `EvenDecomp.lift_APCycle`!
  let L := 2 ^ (e - 1)
  let liftPos : Finset (Fin (2 ^ e * M)) :=
    (S2_set M ×ˢ Finset.range L).image (fun sc : Fin M × ℕ => ((liftOdd sc.1 + 2 * sc.2 * M : ℕ) : Fin (2 ^ e * M)))
  let P1 : Finset (Fin (2 ^ e * M)) := liftPos ∪ liftPos.image (-·)
  have hS2_asym : ∀ s ∈ S2_set M, -s ∉ S2_set M := by
    intro s hs hns
    simp only [S2_set, Finset.mem_image, Finset.mem_Icc] at hs hns
    obtain ⟨a, ⟨ha1, ha2⟩, rfl⟩ := hs
    obtain ⟨b, ⟨hb1, hb2⟩, hba⟩ := hns
    have hval := congrArg Fin.val hba
    have h1 : (a : Fin M).val = a := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have h2 : (b : Fin M).val = b := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [fin_val_neg_of_ne_zero (a : Fin M) (by omega), h1, h2] at hval
    omega
  have hP1_dec : EvenDecomp (2 ^ e * M) P1 :=
    EvenDecomp.lift_APCycle hM_odd (by omega) he1 hS2_asym (stepDecomp_S2_set M hM5 hM_odd h3_ndvd_M)
  have hP1_sym : ∀ s ∈ P1, -s ∈ P1 := by
    intro s hs; dsimp [P1] at hs ⊢
    rcases Finset.mem_union.mp hs with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      rw [neg_neg]; exact Finset.mem_union_left _ hy
  -- Characterize `P1` via `s.val % M`: `s ∈ P1 ↔ s.val % 2 = 1 ∧ 2 ≤ s.val % M ∧ s.val % M ≤ M - 2`!
  have h2e_eq : 2 ^ e = 2 * L := by
    dsimp [L]; conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
  have hP1_char : ∀ s : Fin (2 ^ e * M), s ∈ P1 ↔
      s.val % 2 = 1 ∧ 2 ≤ s.val % M ∧ s.val % M ≤ M - 2 := by
    intro s
    have hM_dvd : M ∣ 2 ^ e * M := ⟨2 ^ e, by ring⟩
    constructor
    · intro hs
      have hpos_prop : ∀ x ∈ liftPos, x.val % 2 = 1 ∧ 2 ≤ x.val % M ∧ x.val % M ≤ (M - 1) / 2 := by
        intro x hx
        simp only [liftPos, Finset.mem_image, Finset.mem_product, Finset.mem_range, S2_set, Finset.mem_Icc] at hx
        obtain ⟨⟨a, c⟩, ⟨⟨r, ⟨hr1, hr2⟩, rfl⟩, hc⟩, rfl⟩ := hx
        have hlt : liftOdd (r : Fin M) + 2 * c * M < 2 ^ e * M := by
          have h1 := liftOdd_lt (r : Fin M)
          have h2 : 2 * (c + 1) * M ≤ 2 * L * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 hc)
          have h3 : 2 * L * M = 2 ^ e * M := by rw [h2e_eq]
          have h4 : 2 * c * M + 2 * M = 2 * (c + 1) * M := by ring
          omega
        rw [Fin.val_natCast, Nat.mod_eq_of_lt hlt]
        have hodd : (liftOdd (r : Fin M) + 2 * c * M) % 2 = 1 := by
          rw [Nat.add_mod, show 2 * c * M = 2 * (c * M) by ring, Nat.mul_mod_right, add_zero, Nat.mod_mod]
          exact liftOdd_odd hM_odd (r : Fin M)
        have hmod : (liftOdd (r : Fin M) + 2 * c * M) % M = r := by
          rw [show 2 * c * M = (2 * c) * M by ring, Nat.add_mul_mod_self_right, liftOdd_mod,
              Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
      rcases Finset.mem_union.mp hs with h | h
      · have hp := hpos_prop s h; omega
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        have hp := hpos_prop y hy
        have hnv : (-y).val = 2 ^ e * M - y.val := fin_val_neg_of_ne_zero y (by omega)
        have hmod : (-y).val % M = M - y.val % M := by
          rw [hnv]
          have hsum : (2 ^ e * M - y.val + y.val % M) % M = 0 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (le_of_lt y.isLt)]
            exact Nat.mul_mod_left _ M
          exact mod_neg_eq (by omega) (by omega) hsum
        omega
    · rintro ⟨hodd, hlo, hhi⟩
      by_cases hhalf : s.val % M ≤ (M - 1) / 2
      · refine Finset.mem_union_left _ ?_
        simp only [liftPos, Finset.mem_image, Finset.mem_product, Finset.mem_range, S2_set, Finset.mem_Icc]
        let r := s.val % M
        have hr_lt : r < M := Nat.mod_lt _ (by omega)
        have hlo_eq : liftOdd (r : Fin M) % 2 = 1 := liftOdd_odd hM_odd (r : Fin M)
        have hlo_mod : liftOdd (r : Fin M) % M = r := by rw [liftOdd_mod, Fin.val_natCast, Nat.mod_eq_of_lt hr_lt]
        have hlo_le : liftOdd (r : Fin M) ≤ s.val := by
          dsimp [liftOdd]; simp only [Fin.val_natCast, Nat.mod_eq_of_lt hr_lt]
          split_ifs with hro
          · exact Nat.mod_le s.val M
          · have hq : 1 ≤ s.val / M := by
              by_contra h0
              have hq0 : s.val / M = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
              have hd := Nat.div_add_mod s.val M
              rw [hq0, mul_zero, zero_add] at hd
              rw [← hd] at hodd; exact hro hodd
            have hd := Nat.div_add_mod s.val M
            have hMle : M ≤ M * (s.val / M) := Nat.le_mul_of_pos_right M hq
            dsimp [r]; linarith
        have hdiff_2M : (2 * M) ∣ (s.val - liftOdd (r : Fin M)) := by
          have hd2 : 2 ∣ (s.val - liftOdd (r : Fin M)) := by omega
          have hdM : M ∣ (s.val - liftOdd (r : Fin M)) := by
            have h1 : ((s.val - liftOdd (r : Fin M)) + liftOdd (r : Fin M)) % M = liftOdd (r : Fin M) % M := by
              rw [Nat.sub_add_cancel hlo_le, hlo_mod]
            exact Nat.dvd_of_mod_eq_zero (mod_eq_zero_of_add_mod_eq (by omega) h1)
          exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)) hd2 hdM)
        obtain ⟨c, hc⟩ := hdiff_2M
        have hc_lt : c < L := by
          by_contra hge
          have h1 : 2 * M * L ≤ 2 * M * c := Nat.mul_le_mul_left (2 * M) (by omega)
          have h2 : 2 * M * L = 2 ^ e * M := by rw [h2e_eq]; ring
          have := s.isLt; omega
        refine ⟨⟨(r : Fin M), c⟩, ⟨⟨r, ⟨hlo, hhalf⟩, rfl⟩, hc_lt⟩, Fin.ext ?_⟩
        have hsum : liftOdd (r : Fin M) + 2 * c * M = s.val := by
          have : 2 * c * M = 2 * M * c := by ring
          omega
        rw [Fin.val_natCast, hsum, Nat.mod_eq_of_lt s.isLt]
      · refine Finset.mem_union_right _ ?_
        have hns_odd : (-s).val % 2 = 1 := by rw [fin_val_neg_of_ne_zero s (by omega)]; omega
        have hns_mod : (-s).val % M = M - s.val % M := by
          rw [fin_val_neg_of_ne_zero s (by omega)]
          have hsum : (2 ^ e * M - s.val + s.val % M) % M = 0 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (le_of_lt s.isLt)]
            exact Nat.mul_mod_left _ M
          exact mod_neg_eq (by omega) (by omega) hsum
        have hns_mem : -s ∈ liftPos := by
          simp only [liftPos, Finset.mem_image, Finset.mem_product, Finset.mem_range, S2_set, Finset.mem_Icc]
          let r := (-s).val % M
          have hr_bounds : 2 ≤ r ∧ r ≤ (M - 1) / 2 := by dsimp [r]; omega
          have hr_lt : r < M := by omega
          have hlo_eq : liftOdd (r : Fin M) % 2 = 1 := liftOdd_odd hM_odd (r : Fin M)
          have hlo_mod : liftOdd (r : Fin M) % M = r := by rw [liftOdd_mod, Fin.val_natCast, Nat.mod_eq_of_lt hr_lt]
          have hlo_le : liftOdd (r : Fin M) ≤ (-s).val := by
            dsimp [liftOdd]; simp only [Fin.val_natCast, Nat.mod_eq_of_lt hr_lt]
            split_ifs with hro
            · exact Nat.mod_le (-s).val M
            · have hq : 1 ≤ (-s).val / M := by
                by_contra h0
                have hq0 : (-s).val / M = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
                have hd := Nat.div_add_mod (-s).val M
                rw [hq0, mul_zero, zero_add] at hd
                rw [← hd] at hns_odd; exact hro hns_odd
              have hd := Nat.div_add_mod (-s).val M
              have hMle : M ≤ M * ((-s).val / M) := Nat.le_mul_of_pos_right M hq
              dsimp [r]; linarith
          have hdiff_2M : (2 * M) ∣ ((-s).val - liftOdd (r : Fin M)) := by
            have hd2 : 2 ∣ ((-s).val - liftOdd (r : Fin M)) := by omega
            have hdM : M ∣ ((-s).val - liftOdd (r : Fin M)) := by
              have h1 : (((-s).val - liftOdd (r : Fin M)) + liftOdd (r : Fin M)) % M = liftOdd (r : Fin M) % M := by
                rw [Nat.sub_add_cancel hlo_le, hlo_mod]
              exact Nat.dvd_of_mod_eq_zero (mod_eq_zero_of_add_mod_eq (by omega) h1)
            exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)) hd2 hdM)
          obtain ⟨c, hc⟩ := hdiff_2M
          have hc_lt : c < L := by
            by_contra hge
            have h1 : 2 * M * L ≤ 2 * M * c := Nat.mul_le_mul_left (2 * M) (by omega)
            have h2 : 2 * M * L = 2 ^ e * M := by rw [h2e_eq]; ring
            have := (-s).isLt; omega
          refine ⟨⟨(r : Fin M), c⟩, ⟨⟨r, hr_bounds, rfl⟩, hc_lt⟩, Fin.ext ?_⟩
          have hsum : liftOdd (r : Fin M) + 2 * c * M = (-s).val := by
            have : 2 * c * M = 2 * M * c := by ring
            omega
          rw [Fin.val_natCast, hsum, Nat.mod_eq_of_lt (-s).isLt]
        exact Finset.mem_image.mpr ⟨-s, hns_mem, neg_neg s⟩
  have hP1_sub : P1 ⊆ targetEven (2 ^ e * M) := by
    letI : DecidablePred (keepRowEven (2 ^ e * M)) := Classical.decPred _
    intro s hs
    have ⟨hodd, hlo, hhi⟩ := (hP1_char s).mp hs
    simp only [targetEven, keepRowEven, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro h1; rw [h1, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 ^ e * M)] at hlo
      rw [Nat.mod_eq_of_lt (by omega : 1 < M)] at hlo; omega
    · intro hm1
      have hv : s.val = 2 ^ e * M - 1 := by
        rw [hm1, fin_val_neg_of_ne_zero (1 : Fin (2 ^ e * M)), Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        · rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]; omega
      have hmod : s.val % M = M - 1 := by
        rw [hv]
        have hsum : (2 ^ e * M - 1 + 1) % M = 0 := by rw [Nat.sub_add_cancel (by omega)]; exact Nat.mul_mod_left _ M
        exact mod_neg_eq (by omega) (by omega) hsum
      omega
    · intro _ hval
      have hdiv2 : (2 ^ e * M) / 2 = L * M := by rw [h2e_eq, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv2] at hval
      rw [hval, Nat.mul_mod_left] at hlo; omega
  -- Helper: any `s ∈ targetEven (2^e * M) \ P1` with `s.val % M ≠ 0` is a unit mod `2^e * M`!
  have hrem_unit_of_ne0 : ∀ s ∈ targetEven (2 ^ e * M), s ∉ P1 → s.val % M ≠ 0 →
      Nat.Coprime s.val (2 ^ e * M) := by
    letI : DecidablePred (keepRowEven (2 ^ e * M)) := Classical.decPred _
    intro s hs hnP1 hne0
    simp only [targetEven, keepRowEven, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hs
    have hodd : s.val % 2 = 1 := by omega
    have hcop2e : Nat.Coprime s.val (2 ^ e) :=
      (Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm)
    have hmod_1_or_m1 : s.val % M = 1 ∨ s.val % M = M - 1 := by
      by_contra h
      apply hnP1
      rw [hP1_char s]
      have hlt : s.val % M < M := Nat.mod_lt _ (by omega)
      omega
    have hcopM : Nat.Coprime s.val M := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
      rcases hmod_1_or_m1 with h1 | hm1
      · rw [h1]; exact Nat.gcd_one_left M
      · rw [hm1]; exact (coprime_sub_self_q (by omega) (Nat.coprime_one_left M)).gcd_eq_one
    exact Nat.Coprime.mul_right hcop2e hcopM
  -- Split on `e = 1`, `e = 2`, `e ≥ 3`!
  by_cases he1_eq : e = 1
  · -- Case `e = 1` (`k = 2 * M`): NO element of `targetEven (2 * M)` has `s.val % M = 0`!
    have hrem_units : EvenDecomp (2 ^ e * M) (targetEven (2 ^ e * M) \ P1) := by
      apply hdecomp_units' _
      · intro s hs; rw [Finset.mem_sdiff] at hs ⊢
        exact ⟨htarget_sym' s hs.1, fun h => hs.2 (by simpa using hP1_sym (-s) h)⟩
      · intro s hs
        rw [Finset.mem_sdiff] at hs
        apply hrem_unit_of_ne0 s hs.1 hs.2
        intro hm0
        letI : DecidablePred (keepRowEven (2 ^ e * M)) := Classical.decPred _
        have hst := hs.1
        simp only [targetEven, keepRowEven, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and] at hst
        have h2M : 2 ^ e * M = 2 * M := by rw [he1_eq]; ring
        have hs_lt : s.val < 2 * M := by have := s.isLt; omega
        have hmod4 : (2 ^ e * M) % 4 = 2 := by rw [h2M]; omega
        have hdiv2 : (2 ^ e * M) / 2 = M := by rw [h2M]; omega
        have hq := Nat.dvd_of_mod_eq_zero hm0
        obtain ⟨r, hr⟩ := hq
        have : r = 1 := by
          have : r * M < 2 * M := by linarith
          have hr_lt2 : r < 2 := by nlinarith
          have : r ≠ 0 := by intro h0; subst h0; omega
          omega
        subst this
        exact hst.2.2.2 hmod4 (by omega)
    have hun : P1 ∪ (targetEven (2 ^ e * M) \ P1) = targetEven (2 ^ e * M) := Finset.union_sdiff_of_subset hP1_sub
    rw [← hun]
    exact EvenDecomp.union (by rw [Finset.disjoint_left]; intro x hx hxs; exact (Finset.mem_sdiff.mp hxs).2 hx) hP1_dec hrem_units
  · by_cases he2_eq : e = 2
    · -- Case `e = 2` (`k = 4 * M`): pair `{M, -M}` with `{2*M - 1, -(2*M - 1)}` via `EvenDecomp.zigzag_e2`!
      have h4M_eq : 2 ^ e * M = 4 * M := by rw [he2_eq]; norm_num
      letI : NeZero (4 * M) := ⟨by omega⟩
      have hcast_e2 : ∀ {a b : ℕ} [NeZero a] [NeZero b], a = b →
          EvenDecomp b (targetEven b) → EvenDecomp a (targetEven a) := by
        intro a b _ _ hab; subst hab; exact id
      apply hcast_e2 h4M_eq
      -- Transport `P1` and helpers to `4 * M`!
      have hP1_dec4 : EvenDecomp (4 * M) ((S2_set M ×ˢ Finset.range 2).image
          (fun sc : Fin M × ℕ => ((liftOdd sc.1 + 2 * sc.2 * M : ℕ) : Fin (4 * M))) ∪
          ((S2_set M ×ˢ Finset.range 2).image
          (fun sc : Fin M × ℕ => ((liftOdd sc.1 + 2 * sc.2 * M : ℕ) : Fin (4 * M)))).image (-·)) :=
        EvenDecomp.lift_APCycle (e := 2) hM_odd (by omega) (by omega) hS2_asym (stepDecomp_S2_set M hM5 hM_odd h3_ndvd_M)
      have hcast_units4 : ∀ T : Finset (Fin (4 * M)),
          (∀ s ∈ T, -s ∈ T) → (∀ s ∈ T, Nat.Coprime s.val (4 * M)) → EvenDecomp (4 * M) T := by
        have hcast : ∀ {a b : ℕ} [NeZero a] [NeZero b], a = b →
            (∀ T : Finset (Fin a), (∀ s ∈ T, -s ∈ T) → (∀ s ∈ T, Nat.Coprime s.val a) → EvenDecomp a T) →
            (∀ T : Finset (Fin b), (∀ s ∈ T, -s ∈ T) → (∀ s ∈ T, Nat.Coprime s.val b) → EvenDecomp b T) := by
          intro a b _ _ hab; subst hab; exact id
        exact hcast h4M_eq hdecomp_units'
      have hcast_sym4 : ∀ s ∈ targetEven (4 * M), -s ∈ targetEven (4 * M) := by
        have hcast : ∀ {a b : ℕ} [NeZero a] [NeZero b], a = b →
            (∀ s ∈ targetEven a, -s ∈ targetEven a) → (∀ s ∈ targetEven b, -s ∈ targetEven b) := by
          intro a b _ _ hab; subst hab; exact id
        exact hcast h4M_eq htarget_sym'
      let liftPos4 : Finset (Fin (4 * M)) :=
        (S2_set M ×ˢ Finset.range 2).image (fun sc : Fin M × ℕ => ((liftOdd sc.1 + 2 * sc.2 * M : ℕ) : Fin (4 * M)))
      let P1_4 : Finset (Fin (4 * M)) := liftPos4 ∪ liftPos4.image (-·)
      have hP1_4_char : ∀ s : Fin (4 * M), s ∈ P1_4 ↔ s.val % 2 = 1 ∧ 2 ≤ s.val % M ∧ s.val % M ≤ M - 2 := by
        have hcast : ∀ {a b : ℕ} [NeZero a] [NeZero b] (hab : a = b) (e' : ℕ) (he' : e' = 2)
            (heq : a = 2 ^ e' * M),
            (∀ s : Fin (2 ^ e' * M), s ∈
              ((S2_set M ×ˢ Finset.range (2 ^ (e' - 1))).image
                (fun sc : Fin M × ℕ => ((liftOdd sc.1 + 2 * sc.2 * M : ℕ) : Fin (2 ^ e' * M))) ∪
              ((S2_set M ×ˢ Finset.range (2 ^ (e' - 1))).image
                (fun sc : Fin M × ℕ => ((liftOdd sc.1 + 2 * sc.2 * M : ℕ) : Fin (2 ^ e' * M)))).image (-·)) ↔
              s.val % 2 = 1 ∧ 2 ≤ s.val % M ∧ s.val % M ≤ M - 2) →
            (∀ s : Fin (4 * M), s ∈ P1_4 ↔ s.val % 2 = 1 ∧ 2 ≤ s.val % M ∧ s.val % M ≤ M - 2) := by
          intro a b _ _ hab e' he' _ h
          subst he'; exact h
        exact hcast rfl e he2_eq rfl hP1_char
      have hP1_4_sym : ∀ s ∈ P1_4, -s ∈ P1_4 := by
        intro s hs; rw [hP1_4_char] at hs ⊢
        have hnv : (-s).val = 4 * M - s.val := fin_val_neg_of_ne_zero s (by omega)
        have hmod : (-s).val % M = M - s.val % M := by
          rw [hnv]
          have hsum : (4 * M - s.val + s.val % M) % M = 0 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (le_of_lt s.isLt)]
            exact Nat.mul_mod_left 4 M
          exact mod_neg_eq (by omega) (by omega) hsum
        omega
      have hP1_4_sub : P1_4 ⊆ targetEven (4 * M) := by
        letI : DecidablePred (keepRowEven (4 * M)) := Classical.decPred _
        intro s hs; have ⟨hodd, hlo, hhi⟩ := (hP1_4_char s).mp hs
        simp only [targetEven, keepRowEven, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and]
        refine ⟨by omega, ?_, ?_, fun h => by omega⟩
        · intro h1; rw [h1, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 4 * M), Nat.mod_eq_of_lt (by omega : 1 < M)] at hlo; omega
        · intro hm1
          have hv : s.val = 4 * M - 1 := by
            rw [hm1, fin_val_neg_of_ne_zero (1 : Fin (4 * M)), Fin.val_one', Nat.mod_eq_of_lt (by omega)]
            · rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]; omega
          have hmod : s.val % M = M - 1 := by
            rw [hv]; exact mod_neg_eq (by omega) (by omega) (by rw [Nat.sub_add_cancel (by omega)]; exact Nat.mul_mod_left 4 M)
          omega
      let s1 : Fin (4 * M) := (M : Fin (4 * M))
      let u : Fin (4 * M) := ((2 * M - 1 : ℕ) : Fin (4 * M))
      let P2 : Finset (Fin (4 * M)) := {s1, -s1, u, -u}
      have hP2_dec : EvenDecomp (4 * M) P2 := EvenDecomp.zigzag_e2 hM5 hM_odd
      have hP2_sym : ∀ s ∈ P2, -s ∈ P2 := by
        intro s hs; simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        rcases hs with rfl | rfl | rfl | rfl <;> simp
      have hP2_vals : ∀ s ∈ P2, s.val = M ∨ s.val = 3 * M ∨ s.val = 2 * M - 1 ∨ s.val = 2 * M + 1 := by
        intro s hs; simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hs
        have hs1v : s1.val = M := by dsimp [s1]; exact Nat.mod_eq_of_lt (by omega)
        have huv : u.val = 2 * M - 1 := by dsimp [u]; exact Nat.mod_eq_of_lt (by omega)
        rcases hs with rfl | rfl | rfl | rfl
        · exact Or.inl hs1v
        · right; left; rw [fin_val_neg_of_ne_zero s1 (by omega), hs1v]; omega
        · right; right; left; exact huv
        · right; right; right; rw [fin_val_neg_of_ne_zero u (by omega), huv]; omega
      have hP2_sub : P2 ⊆ targetEven (4 * M) := by
        letI : DecidablePred (keepRowEven (4 * M)) := Classical.decPred _
        intro s hs
        have hv := hP2_vals s hs
        simp only [targetEven, keepRowEven, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and]
        have h1v : (1 : Fin (4 * M)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        have hm1v : (-1 : Fin (4 * M)).val = 4 * M - 1 := by
          rw [fin_val_neg_of_ne_zero (1 : Fin (4 * M)) (by omega), h1v]
        refine ⟨by rcases hv with h | h | h | h <;> omega,
                fun h => by have := congrArg Fin.val h; rcases hv with h2 | h2 | h2 | h2 <;> omega,
                fun h => by have := congrArg Fin.val h; rcases hv with h2 | h2 | h2 | h2 <;> omega,
                fun h4 _ => by omega⟩
      have hP12_disj : Disjoint P1_4 P2 := by
        rw [Finset.disjoint_left]; intro s h1 h2
        have ⟨_, hlo, hhi⟩ := (hP1_4_char s).mp h1
        rcases hP2_vals s h2 with hv | hv | hv | hv
        · rw [hv, Nat.mod_self] at hlo; omega
        · rw [hv, Nat.mul_mod_left] at hlo; omega
        · have : s.val % M = M - 1 := by
            rw [hv, show 2 * M - 1 = 1 * M + (M - 1) by omega, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : s.val % M = 1 := by
            rw [hv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
      have hrem_units : EvenDecomp (4 * M) (targetEven (4 * M) \ (P1_4 ∪ P2)) := by
        apply hcast_units4 _
        · intro s hs; rw [Finset.mem_sdiff] at hs ⊢
          refine ⟨hcast_sym4 s hs.1, fun h => hs.2 ?_⟩
          rcases Finset.mem_union.mp h with h1 | h2
          · exact Finset.mem_union_left _ (by simpa using hP1_4_sym (-s) h1)
          · exact Finset.mem_union_right _ (by simpa using hP2_sym (-s) h2)
        · intro s hs
          rw [Finset.mem_sdiff] at hs
          letI : DecidablePred (keepRowEven (4 * M)) := Classical.decPred _
          have hst := hs.1
          simp only [targetEven, keepRowEven, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hst
          have hodd : s.val % 2 = 1 := by omega
          have hne0 : s.val % M ≠ 0 := by
            intro hm0
            obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hm0
            have hr_lt4 : r < 4 := by have := s.isLt; nlinarith
            have hr_odd : r % 2 = 1 := by rw [hr, Nat.mul_mod, hM_odd] at hodd; omega
            have hr13 : r = 1 ∨ r = 3 := by omega
            apply hs.2; refine Finset.mem_union_right _ ?_
            simp only [P2, Finset.mem_insert, Finset.mem_singleton]
            rcases hr13 with rfl | rfl
            · left; apply Fin.ext; rw [hr, mul_one]; dsimp [s1]; exact (Nat.mod_eq_of_lt (by omega)).symm
            · right; left; apply Fin.ext
              rw [hr, fin_val_neg_of_ne_zero s1]
              · dsimp [s1]; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · dsimp [s1]; rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hmod_1_or_m1 : s.val % M = 1 ∨ s.val % M = M - 1 := by
            by_contra h
            apply hs.2; refine Finset.mem_union_left _ ?_
            rw [hP1_4_char s]; have hlt := Nat.mod_lt s.val (by omega : 0 < M); omega
          have hcop4 : Nat.Coprime s.val 4 := by
            have : Nat.Coprime s.val 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
            simpa using Nat.Coprime.pow_right 2 this
          have hcopM : Nat.Coprime s.val M := by
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
            rcases hmod_1_or_m1 with h1 | hm1
            · rw [h1]; exact Nat.gcd_one_left M
            · rw [hm1]; exact (coprime_sub_self_q (by omega) (Nat.coprime_one_left M)).gcd_eq_one
          exact Nat.Coprime.mul_right hcop4 hcopM
      have hun : (P1_4 ∪ P2) ∪ (targetEven (4 * M) \ (P1_4 ∪ P2)) = targetEven (4 * M) :=
        Finset.union_sdiff_of_subset (Finset.union_subset hP1_4_sub hP2_sub)
      rw [← hun]
      exact EvenDecomp.union (by rw [Finset.disjoint_left]; intro x hx hxs; exact (Finset.mem_sdiff.mp hxs).2 hx) (EvenDecomp.union hP12_disj hP1_dec4 hP2_dec) hrem_units
    · -- Case `e ≥ 3`: pair EVERY odd `j ∈ {1, 3, ..., L - 1}` (`j = 2*idx + 1`, `idx < 2^(e-2)`)
      -- with its unique `u_s(idx) ≡ j * M (mod 2^e)`, `u_s(idx) ≡ ±1 (mod M)` via `EvenDecomp.coset_e3`!
      have he3 : 3 ≤ e := by omega
      have h2e_ge8 : 8 ≤ 2 ^ e := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he3
      let L2 := 2 ^ (e - 2)
      have hL_2L2 : L = 2 * L2 := by dsimp [L, L2]; rw [show e - 1 = (e - 2) + 1 by omega, pow_succ, mul_comm]
      have hcop_2e_M : Nat.Coprime (2 ^ e) M :=
        Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
      obtain ⟨inv2e, hinv_eq⟩ := exists_mod_inv hcop_2e_M (by omega : 1 < M)
      let jOf (idx : Fin L2) : ℕ := 2 * idx.val + 1
      let signOf (idx : Fin L2) : ℕ := if (jOf idx * M) % (2 ^ e) = 1 then M - 1 else 1
      let uNat (idx : Fin L2) : ℕ := jOf idx * M + ((signOf idx * inv2e) % M) * 2 ^ e
      let s1Of (idx : Fin L2) : Fin (2 ^ e * M) := ((jOf idx * M : ℕ) : Fin (2 ^ e * M))
      let uOf (idx : Fin L2) : Fin (2 ^ e * M) := ((uNat idx : ℕ) : Fin (2 ^ e * M))
      let quadSet (idx : Fin L2) : Finset (Fin (2 ^ e * M)) := {s1Of idx, -(s1Of idx), uOf idx, -(uOf idx)}
      have hu_mod2e : ∀ idx : Fin L2, (uOf idx).val % (2 ^ e) = (jOf idx * M) % (2 ^ e) := by
        intro idx
        have h2e_k : 2 ^ e ∣ 2 ^ e * M := ⟨M, rfl⟩
        dsimp [uOf, uNat]
        rw [Nat.mod_mod_of_dvd _ h2e_k, Nat.add_mul_mod_self_right]
      have hu_modM : ∀ idx : Fin L2, (uOf idx).val % M = signOf idx := by
        intro idx
        have hM_k : M ∣ 2 ^ e * M := ⟨2 ^ e, by ring⟩
        dsimp [uOf, uNat]
        rw [Nat.mod_mod_of_dvd _ hM_k, Nat.mul_add_mod_self_right,
            Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc, Nat.mul_mod, mul_comm inv2e (2 ^ e),
            hinv_eq, mul_one, Nat.mod_mod]
        dsimp [signOf]; split_ifs <;> exact Nat.mod_eq_of_lt (by omega)
      have hu_modM_1m1 : ∀ idx : Fin L2, (uOf idx).val % M = 1 ∨ (uOf idx).val % M = M - 1 := by
        intro idx; rw [hu_modM idx]; dsimp [signOf]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hquad_dec : ∀ idx : Fin L2, EvenDecomp (2 ^ e * M) (quadSet idx) := fun idx =>
        EvenDecomp.coset_e3 hM5 hM_odd he3 (jOf idx) (by dsimp [jOf]; omega) (by dsimp [jOf]; omega)
          (uOf idx) (hu_mod2e idx) (hu_modM_1m1 idx)
      have hquad_sym : ∀ idx : Fin L2, ∀ s ∈ quadSet idx, -s ∈ quadSet idx := by
        intro idx s hs; simp only [quadSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        rcases hs with rfl | rfl | rfl | rfl <;> simp
      -- Every element of `quadSet idx` has `s.val % 2^e ≡ ±(jOf idx * M) (mod 2^e)`!
      have hquad_mod2e : ∀ idx : Fin L2, ∀ s ∈ quadSet idx,
          s.val % (2 ^ e) = (jOf idx * M) % (2 ^ e) ∨
          (s.val + jOf idx * M) % (2 ^ e) = 0 := by
        intro idx s hs
        have h2e_k : 2 ^ e ∣ 2 ^ e * M := ⟨M, rfl⟩
        have hs1v : (s1Of idx).val = jOf idx * M := by
          dsimp [s1Of]; exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by dsimp [jOf]; omega) (by omega))
        have hneg_add : ∀ x : Fin (2 ^ e * M), x.val % (2 ^ e) = (jOf idx * M) % (2 ^ e) →
            ((-x).val + jOf idx * M) % (2 ^ e) = 0 := by
          intro x hx
          have hodd_x : x.val % 2 = 1 := by
            have := congrArg (· % 2) hx
            rw [Nat.mod_mod_of_dvd _ ⟨L, h2e_eq⟩, Nat.mod_mod_of_dvd _ ⟨L, h2e_eq⟩, Nat.mul_mod,
                show jOf idx % 2 = 1 by dsimp [jOf]; omega, hM_odd] at this; exact this
          rw [fin_val_neg_of_ne_zero x (by omega)]
          have hsum : (2 ^ e * M - x.val + x.val) % (2 ^ e) = 0 := by
            rw [Nat.sub_add_cancel (le_of_lt x.isLt)]; exact Nat.mul_mod_right _ _
          rw [Nat.add_mod, hx] at hsum
          rw [Nat.add_mod]; exact hsum
        simp only [quadSet, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · left; rw [hs1v]
        · right; exact hneg_add (s1Of idx) (by rw [hs1v])
        · left; exact hu_mod2e idx
        · right; exact hneg_add (uOf idx) (hu_mod2e idx)
      -- Pairwise disjointness of `quadSet idx` across `idx : Fin L2`!
      have hquad_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin L2)) : Set (Fin L2)) quadSet := by
        intro i1 _ i2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro s h1 h2
        have hm1 := hquad_mod2e i1 s h1
        have hm2 := hquad_mod2e i2 s h2
        have hcopM2e : Nat.Coprime (2 ^ e) M := hcop_2e_M
        have hj1_lt : jOf i1 < L := by dsimp [jOf]; omega
        have hj2_lt : jOf i2 < L := by dsimp [jOf]; omega
        have hj_ne : jOf i1 ≠ jOf i2 := by dsimp [jOf]; have := Fin.val_ne_of_ne hne; omega
        have hdiff_imp : (jOf i1 * M) % (2 ^ e) = (jOf i2 * M) % (2 ^ e) → False := by
          intro heq
          rcases lt_or_gt_of_ne hj_ne with hlt | hgt
          · have hadd : (jOf i2 - jOf i1) * M + jOf i1 * M = jOf i2 * M := by zify [le_of_lt hlt]; ring
            have h0 : ((jOf i2 - jOf i1) * M) % (2 ^ e) = 0 :=
              mod_eq_zero_of_add_mod_eq (by positivity) (by rw [hadd, ← heq])
            have hd := hcopM2e.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0)
            have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd; omega
          · have hadd : (jOf i1 - jOf i2) * M + jOf i2 * M = jOf i1 * M := by zify [le_of_lt hgt]; ring
            have h0 : ((jOf i1 - jOf i2) * M) % (2 ^ e) = 0 :=
              mod_eq_zero_of_add_mod_eq (by positivity) (by rw [hadd, heq])
            have hd := hcopM2e.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0)
            have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hd; omega
        have hsum_imp : ((jOf i1 + jOf i2) * M) % (2 ^ e) = 0 → False := by
          intro h0
          have hd := hcopM2e.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0)
          have := Nat.le_of_dvd (by dsimp [jOf]; omega) hd; omega
        rcases hm1 with a1 | a1 <;> rcases hm2 with a2 | a2
        · exact hdiff_imp (a1.symm.trans a2)
        · exact hsum_imp (by rw [add_mul, Nat.add_mod, ← a1, ← Nat.add_mod]; exact a2)
        · exact hsum_imp (by rw [add_mul, add_comm, Nat.add_mod, ← a2, ← Nat.add_mod]; exact a1)
        · apply hdiff_imp
          rw [Nat.add_mod, add_comm] at a1 a2
          exact mod_eq_of_add_mod_eq (by positivity) (a1.trans a2.symm)
      -- Assemble `P2 = Finset.univ.biUnion quadSet`!
      let P2 : Finset (Fin (2 ^ e * M)) := Finset.univ.biUnion quadSet
      have hdecomp_biUnion : ∀ (I : Finset (Fin L2)),
          EvenDecomp (2 ^ e * M) (I.biUnion quadSet) := by
        intro I
        induction I using Finset.induction_on with
        | empty => simpa using EvenDecomp.empty (2 ^ e * M)
        | insert a s ha ihI =>
          rw [Finset.biUnion_insert]
          have hdisj : Disjoint (quadSet a) (s.biUnion quadSet) := by
            rw [Finset.disjoint_biUnion_right]
            intro b hb
            exact hquad_disj (Finset.mem_univ a) (Finset.mem_univ b) (fun h => ha (h ▸ hb))
          exact EvenDecomp.union hdisj (hquad_dec a) ihI
      have hP2_dec : EvenDecomp (2 ^ e * M) P2 := hdecomp_biUnion Finset.univ
      have hP2_sym : ∀ s ∈ P2, -s ∈ P2 := by
        intro s hs; simp only [P2, Finset.mem_biUnion, Finset.mem_univ, true_and] at hs ⊢
        obtain ⟨idx, hidx⟩ := hs; exact ⟨idx, hquad_sym idx s hidx⟩
      -- Show `P2 ⊆ targetEven (2^e * M)` and `Disjoint P1 P2`!
      have hP2_modM : ∀ s ∈ P2, s.val % M = 0 ∨ s.val % M = 1 ∨ s.val % M = M - 1 := by
        intro s hs
        simp only [P2, Finset.mem_biUnion, Finset.mem_univ, true_and, quadSet,
          Finset.mem_insert, Finset.mem_singleton] at hs
        obtain ⟨idx, rfl | rfl | rfl | rfl⟩ := hs
        · left; dsimp [s1Of]; rw [Nat.mod_mod_of_dvd _ ⟨2 ^ e, by ring⟩, Nat.mul_mod_left]
        · left
          have hs1v : (s1Of idx).val = jOf idx * M := by
            dsimp [s1Of]; exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by dsimp [jOf]; omega) (by omega))
          have hs1_ne0 : (s1Of idx).val ≠ 0 := by rw [hs1v]; exact Nat.mul_ne_zero (by dsimp [jOf]; omega) (by omega)
          rw [fin_val_neg_of_ne_zero (s1Of idx) hs1_ne0, hs1v]
          have : 2 ^ e * M - jOf idx * M = (2 ^ e - jOf idx) * M := by
            zify [show jOf idx ≤ 2 ^ e by dsimp [jOf]; omega,
                  le_of_lt (Nat.mul_lt_mul_of_pos_right (by dsimp [jOf]; omega : jOf idx < 2 ^ e) (by omega : 0 < M))]; ring
          rw [this]; exact Nat.mul_mod_left _ M
        · right; exact hu_modM_1m1 idx
        · right
          have hu_odd : (uOf idx).val % 2 = 1 := by
            have := congrArg (· % 2) (hu_mod2e idx)
            rw [Nat.mod_mod_of_dvd _ ⟨L, h2e_eq⟩, Nat.mod_mod_of_dvd _ ⟨L, h2e_eq⟩, Nat.mul_mod,
                show jOf idx % 2 = 1 by dsimp [jOf]; omega, hM_odd] at this; exact this
          rw [fin_val_neg_of_ne_zero (uOf idx) (by omega)]
          have h1 : (2 ^ e * M - (uOf idx).val + (uOf idx).val) % M = 0 := by
            rw [Nat.sub_add_cancel (le_of_lt (uOf idx).isLt)]; exact Nat.mul_mod_left _ M
          rcases hu_modM_1m1 idx with h | h
          · right
            have h2 : (2 ^ e * M - (uOf idx).val + 1) % M = 0 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M), ← h, ← Nat.add_mod]; exact h1
            exact mod_neg_eq (by omega) (by omega) h2
          · left
            have h2 : (2 ^ e * M - (uOf idx).val + (M - 1)) % M = 0 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : M - 1 < M), ← h, ← Nat.add_mod]; exact h1
            have h3 := mod_neg_eq (by omega : 0 < M - 1) (by omega : M - 1 < M) h2
            rw [h3]; omega
      have hP12_disj : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]; intro s h1 h2
        have ⟨_, hlo, hhi⟩ := (hP1_char s).mp h1
        rcases hP2_modM s h2 with h | h | h <;> omega
      have hP2_sub : P2 ⊆ targetEven (2 ^ e * M) := by
        letI : DecidablePred (keepRowEven (2 ^ e * M)) := Classical.decPred _
        intro s hs
        simp only [P2, Finset.mem_biUnion, Finset.mem_univ, true_and] at hs
        obtain ⟨idx, hq⟩ := hs
        have hm2e := hquad_mod2e idx s hq
        have hodd : s.val % 2 = 1 := by
          have hjm_odd : (jOf idx * M) % 2 = 1 := by rw [Nat.mul_mod, show jOf idx % 2 = 1 by dsimp [jOf]; omega, hM_odd]
          rcases hm2e with h | h
          · have := congrArg (· % 2) h
            rw [Nat.mod_mod_of_dvd _ ⟨L, h2e_eq⟩, Nat.mod_mod_of_dvd _ ⟨L, h2e_eq⟩] at this; omega
          · have := congrArg (· % 2) h
            rw [Nat.mod_mod_of_dvd _ ⟨L, h2e_eq⟩, Nat.add_mod] at this; omega
        have hmod4_0 : (2 ^ e * M) % 4 = 0 := by
          have : 4 ∣ 2 ^ e * M := ⟨2 ^ (e - 2) * M, by (conv_lhs => rw [show e = (e - 2) + 2 by omega, pow_add]); ring⟩
          exact Nat.mod_eq_zero_of_dvd this
        have h1_not_mem : (1 : Fin (2 ^ e * M)) ∉ quadSet idx := by
          intro h1_mem
          have h1v : (1 : Fin (2 ^ e * M)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          simp only [quadSet, Finset.mem_insert, Finset.mem_singleton] at h1_mem
          rcases h1_mem with h | h | h | h
          · have hv := congrArg Fin.val h
            rw [h1v] at hv; dsimp [s1Of] at hv
            rw [Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by dsimp [jOf]; omega) (by omega))] at hv
            have : M ≤ jOf idx * M := Nat.le_mul_of_pos_left M (by dsimp [jOf]; omega); omega
          · have hv := congrArg Fin.val h
            rw [h1v, fin_val_neg_of_ne_zero (s1Of idx)] at hv
            · dsimp [s1Of] at hv
              rw [Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by dsimp [jOf]; omega) (by omega))] at hv
              have : 2 ^ e * M - jOf idx * M ≥ M := by
                have hle : (jOf idx + 1) * M ≤ 2 ^ e * M := Nat.mul_le_mul_right M (by dsimp [jOf]; omega)
                have : jOf idx * M + M ≤ 2 ^ e * M := by linarith
                omega
              omega
            · dsimp [s1Of]; rw [Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by dsimp [jOf]; omega) (by omega))]
              have : M ≤ jOf idx * M := Nat.le_mul_of_pos_left M (by dsimp [jOf]; omega); omega
          · have hm1 := hu_mod2e idx
            have hmM := hu_modM idx
            rw [← h, h1v, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ e)] at hm1
            rw [← h, h1v, Nat.mod_eq_of_lt (by omega : 1 < M)] at hmM
            dsimp [signOf] at hmM; rw [if_pos hm1.symm] at hmM; omega
          · have hu_m1 : uOf idx = -1 := by rw [← neg_neg (uOf idx), ← h]
            have hm1 := hu_mod2e idx
            have hmM := hu_modM idx
            have hm1_val : (-1 : Fin (2 ^ e * M)).val = 2 ^ e * M - 1 := by
              rw [fin_val_neg_of_ne_zero (1 : Fin (2 ^ e * M)) (by omega), h1v]
            have hm1_mod2e : (-1 : Fin (2 ^ e * M)).val % (2 ^ e) = 2 ^ e - 1 := by
              rw [hm1_val]
              exact mod_neg_eq (by omega) (by omega) (by rw [Nat.sub_add_cancel (by omega)]; exact Nat.mul_mod_right _ _)
            have hm1_modM : (-1 : Fin (2 ^ e * M)).val % M = M - 1 := by
              rw [hm1_val]
              exact mod_neg_eq (by omega) (by omega) (by rw [Nat.sub_add_cancel (by omega)]; exact Nat.mul_mod_left _ _)
            rw [hu_m1, hm1_mod2e] at hm1
            rw [hu_m1, hm1_modM] at hmM
            dsimp [signOf] at hmM
            have hne1 : (jOf idx * M) % (2 ^ e) ≠ 1 := by rw [← hm1]; omega
            rw [if_neg hne1] at hmM; omega
        simp only [targetEven, keepRowEven, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and]
        refine ⟨by omega, fun h1 => h1_not_mem (h1 ▸ hq), fun hm1 => ?_, fun h => by omega⟩
        exact h1_not_mem (by have := hquad_sym idx (-1) (hm1 ▸ hq); simpa using this)
      -- Part 3: Remaining elements in `targetEven \ (P1 ∪ P2)` have `s.val % M ≠ 0`, hence ALL UNITS!
      have hrem_units : EvenDecomp (2 ^ e * M) (targetEven (2 ^ e * M) \ (P1 ∪ P2)) := by
        apply hdecomp_units' _
        · intro s hs; rw [Finset.mem_sdiff] at hs ⊢
          refine ⟨htarget_sym' s hs.1, fun h => hs.2 ?_⟩
          rcases Finset.mem_union.mp h with h1 | h2
          · exact Finset.mem_union_left _ (by simpa using hP1_sym (-s) h1)
          · exact Finset.mem_union_right _ (by simpa using hP2_sym (-s) h2)
        · intro s hs
          rw [Finset.mem_sdiff] at hs
          apply hrem_unit_of_ne0 s hs.1 (fun h => hs.2 (Finset.mem_union_left _ h))
          intro hm0
          letI : DecidablePred (keepRowEven (2 ^ e * M)) := Classical.decPred _
          have hst := hs.1
          simp only [targetEven, keepRowEven, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hst
          obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hm0
          have hr_lt : r < 2 ^ e := by have := s.isLt; nlinarith
          have hr_odd : r % 2 = 1 := by
            have : s.val % 2 = 1 := by omega
            rw [hr, Nat.mul_mod, hM_odd] at this; omega
          apply hs.2; refine Finset.mem_union_right _ ?_
          simp only [P2, Finset.mem_biUnion, Finset.mem_univ, true_and, quadSet,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases hrL : r < L
          · refine ⟨⟨r / 2, by omega⟩, Or.inl ?_⟩
            apply Fin.ext; dsimp [s1Of, jOf]
            rw [show 2 * (r / 2) + 1 = r by omega, mul_comm r M, ← hr, Nat.mod_eq_of_lt s.isLt]
          · let r' := 2 ^ e - r
            have hr'_lt : r' < L := by omega
            have hr'_odd : r' % 2 = 1 := by omega
            refine ⟨⟨r' / 2, by omega⟩, Or.inr (Or.inl ?_)⟩
            apply Fin.ext; dsimp [s1Of, jOf]
            have h1 : 2 * (r' / 2) + 1 = r' := by omega
            rw [h1, fin_val_neg_of_ne_zero]
            · rw [Fin.val_natCast, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega : r' < 2 ^ e) (by omega))]
              rw [hr]; dsimp [r']; zify [show r ≤ 2 ^ e by omega, Nat.mul_le_mul_right M (Nat.sub_le (2 ^ e) r)]; ring
            · rw [Fin.val_natCast, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega : r' < 2 ^ e) (by omega))]
              have : M ≤ r' * M := Nat.le_mul_of_pos_left M (by omega); omega
      have hun : (P1 ∪ P2) ∪ (targetEven (2 ^ e * M) \ (P1 ∪ P2)) = targetEven (2 ^ e * M) :=
        Finset.union_sdiff_of_subset (Finset.union_subset hP1_sub hP2_sub)
      rw [← hun]
      exact EvenDecomp.union (by rw [Finset.disjoint_left]; intro x hx hxs; exact (Finset.mem_sdiff.mp hxs).2 hx) (EvenDecomp.union hP12_disj hP1_dec hP2_dec) hrem_units

/-! ### Packing assembly and `OMA.solution` for `R2.H4.R1.H2` -/

private lemma count_range_add_even {k : ℕ} (w : ℕ → Fin k) (o L : ℕ) (a : Fin k) :
    (((List.range (o + L)).filter fun i => w i == a).length : ℤ) =
    (((List.range o).filter fun i => w i == a).length : ℤ) +
    (((List.range L).filter fun i => w (o + i) == a).length : ℤ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show o + (L + 1) = (o + L) + 1 by omega, List.range_succ, List.filter_append,
        List.length_append, Nat.cast_add, ih, List.range_succ, List.filter_append,
        List.length_append, Nat.cast_add]
    simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
    split_ifs <;> simp <;> ring

end DeBruijnEvenPacking

open scoped Fin.CommRing

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R2_H4_R1.H2 := by
  intro k _ hk heven h6
  let N := k / 2
  have h2N : 2 * N = k := by dsimp [N]; omega
  have hN_pos : 0 < N := by dsimp [N]; omega
  have hN_val : (N : Fin k).val = N := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hnegN : -(N : Fin k) = (N : Fin k) := by
    apply Fin.ext; rw [DeBruijnEvenPacking.fin_val_neg_of_ne_zero (N : Fin k) (by omega), hN_val]; omega
  obtain ⟨m, W, hm_card, hW_mem, hW_inj⟩ := DeBruijnEvenPacking.evenDecomp_target k hk heven h6
  have hm_eq : m = k / 4 - 1 := by
    have := DeBruijnEvenPacking.targetEven_card hk heven; omega
  subst hm_eq
  -- Build the palindromic `k`-walk `xfull j` and the `2k`-block `blk j` for each `j : Fin (k / 4 - 1)`!
  let xfull (j : Fin (k / 4 - 1)) (t : ℕ) : Fin k :=
    if t ≤ N then (W j).X t else (W j).X (k - t)
  let blk (j : Fin (k / 4 - 1)) (r : ℕ) : Fin k :=
    if r % 2 = 0 then xfull j (r / 2) else -(xfull j (r / 2))
  let w (i : ℕ) : Fin k :=
    if h : i < (2 * k) * (k / 4 - 1) then
      blk ⟨i / (2 * k), Nat.div_lt_of_lt_mul (by linarith)⟩ (i % (2 * k))
    else 0
  have hxfull_0 : ∀ j, xfull j 0 = 0 := fun j => by dsimp [xfull]; simp [(W j).hX0]
  have hxfull_k : ∀ j, xfull j k = 0 := fun j => by
    dsimp [xfull]; rw [if_neg (by omega), Nat.sub_self, (W j).hX0]
  have hxfull_N : ∀ j, xfull j N = (N : Fin k) := fun j => by
    dsimp [xfull]; rw [if_pos le_rfl]; exact (W j).hXN
  have hblk_0 : ∀ j, blk j 0 = 0 := fun j => by simp [blk, hxfull_0]
  have hblk_1 : ∀ j, blk j 1 = 0 := fun j => by simp [blk, hxfull_0]
  have hw_block : ∀ (j : Fin (k / 4 - 1)) (r : ℕ), r < 2 * k → w ((2 * k) * j.val + r) = blk j r := by
    intro j r hr
    have hlt : (2 * k) * j.val + r < (2 * k) * (k / 4 - 1) := by
      have h1 : (2 * k) * (j.val + 1) ≤ (2 * k) * (k / 4 - 1) := Nat.mul_le_mul_left _ j.isLt
      linarith
    dsimp [w]; rw [dif_pos hlt]
    have hdiv : ((2 * k) * j.val + r) / (2 * k) = j.val := by
      rw [Nat.mul_add_div (by omega : 0 < 2 * k), Nat.div_eq_of_lt hr, add_zero]
    have hmod : ((2 * k) * j.val + r) % (2 * k) = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    simp [hdiv, hmod]
  have hw_end0 : ∀ (j : Fin (k / 4 - 1)), w ((2 * k) * j.val + 2 * k) = 0 := by
    intro j
    by_cases hlast : j.val + 1 < k / 4 - 1
    · have := hw_block ⟨j.val + 1, hlast⟩ 0 (by omega)
      rw [show (2 * k) * (j.val + 1) + 0 = (2 * k) * j.val + 2 * k by ring] at this
      rw [this, hblk_0]
    · dsimp [w]; rw [dif_neg]; intro hlt
      have hj_eq : j.val + 1 = k / 4 - 1 := by omega
      have : (2 * k) * j.val + 2 * k = (2 * k) * (k / 4 - 1) := by
        calc (2 * k) * j.val + 2 * k = (2 * k) * (j.val + 1) := by ring
          _ = (2 * k) * (k / 4 - 1) := by rw [hj_eq]
      omega
  have hw_end1 : ∀ (j : Fin (k / 4 - 1)), w ((2 * k) * j.val + 2 * k + 1) = 0 := by
    intro j
    by_cases hlast : j.val + 1 < k / 4 - 1
    · have := hw_block ⟨j.val + 1, hlast⟩ 1 (by omega)
      rw [show (2 * k) * (j.val + 1) + 1 = (2 * k) * j.val + 2 * k + 1 by ring] at this
      rw [this, hblk_1]
    · dsimp [w]; rw [dif_neg]; intro hlt
      have hj_eq : j.val + 1 = k / 4 - 1 := by omega
      have : (2 * k) * j.val + 2 * k = (2 * k) * (k / 4 - 1) := by
        calc (2 * k) * j.val + 2 * k = (2 * k) * (j.val + 1) := by ring
          _ = (2 * k) * (k / 4 - 1) := by rw [hj_eq]
      omega
  -- Extend `blk` agreeably at `r = 2 * k` and `r = 2 * k + 1`!
  have hw_block_ext : ∀ (j : Fin (k / 4 - 1)) (r : ℕ), r ≤ 2 * k + 1 → w ((2 * k) * j.val + r) = blk j r := by
    intro j r hr
    by_cases hlt : r < 2 * k
    · exact hw_block j r hlt
    · have hcases : r = 2 * k ∨ r = 2 * k + 1 := by omega
      rcases hcases with rfl | rfl
      · rw [hw_end0 j]; dsimp [blk]; simp [show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega, hxfull_k]
      · rw [show (2 * k) * j.val + (2 * k + 1) = (2 * k) * j.val + 2 * k + 1 by omega, hw_end1 j]
        dsimp [blk]; simp [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega, hxfull_k]
  -- Compute `(d_blk j r, d_blk j (r + 1))` for every `r < 2 * k`!
  have hstep_xfull : ∀ (j : Fin (k / 4 - 1)) (t : ℕ), t < k →
      xfull j (t + 1) - xfull j t =
        if t < N then (W j).X (t + 1) - (W j).X t
        else -((W j).X ((k - 1 - t) + 1) - (W j).X (k - 1 - t)) := by
    intro j t ht
    by_cases hlt : t < N
    · rw [if_pos hlt]; dsimp [xfull]; rw [if_pos (by omega), if_pos (by omega)]
    · rw [if_neg hlt]; dsimp [xfull]
      by_cases heq : t = N
      · subst heq
        rw [if_neg (by omega), if_pos le_rfl]
        have h1 : k - (N + 1) = N - 1 := by omega
        have h2 : k - 1 - N = N - 1 := by omega
        have h3 : (N - 1) + 1 = N := by omega
        rw [h1, h2, h3]; abel
      · rw [if_neg (by omega), if_neg (by omega)]
        have h1 : k - (t + 1) = k - 1 - t := by omega
        have h2 : k - t = (k - 1 - t) + 1 := by omega
        rw [h1, h2]; abel
  -- Map `r < 2 * k` to its underlying `(t_edge : Fin N, b_edge : Bool)`!
  -- Specifically:
  --   `r = 2 * t` (`t < N`):       even `d0`, `e_fwd(j, t)` (`b = false, t_edge = t`)
  --   `r = 2 * t` (`N ≤ t < k`):   even `d0`, `e_bwd(j, k - 1 - t)` (`b = true, t_edge = k - 1 - t`)
  --   `r = 2 * t + 1` (`t < N`):   odd  `d0`, `e_bwd(j, t)` (`b = true, t_edge = t`)
  --   `r = 2 * t + 1` (`N ≤ t < k`): odd `d0`, `e_fwd(j, k - 1 - t)` (`b = false, t_edge = k - 1 - t`)
  have hneg2_modN : ∀ a b : Fin k, -(a + a) = -(b + b) → a.val % N = b.val % N := by
    intro a b heq
    have h2 : a + a = b + b := neg_inj.mp heq
    have hv := congrArg Fin.val h2
    simp only [Fin.val_add] at hv
    have ha : a.val < 2 * N := by have := a.isLt; omega
    have hb : b.val < 2 * N := by have := b.isLt; omega
    have hcases : (2 * a.val) % (2 * N) = (2 * b.val) % (2 * N) := by
      simpa [two_mul, h2N] using hv
    have hred2 : ∀ x : ℕ, x < 2 * N → (2 * x) % (2 * N) = if x < N then 2 * x else 2 * x - 2 * N := by
      intro x hx; split_ifs with hlt
      · exact Nat.mod_eq_of_lt (by omega)
      · have h1 : 2 * x = 2 * N + (2 * x - 2 * N) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hred1 : ∀ x : ℕ, x < 2 * N → x % N = if x < N then x else x - N := by
      intro x hx; split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have h1 : x = N + (x - N) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hred2 a.val ha, hred2 b.val hb] at hcases
    rw [hred1 a.val ha, hred1 b.val hb]
    split_ifs at hcases ⊢ <;> omega
  have hd_pair_info : ∀ (j : Fin (k / 4 - 1)) (r : ℕ), r < 2 * k →
      let d0 := blk j (r + 1) - blk j r
      let d1 := blk j (r + 2) - blk j (r + 1)
      let t := r / 2
      (d0.val % 2 = r % 2) ∧
      (d0 + d1 = if r % 2 = 0 then xfull j (t + 1) - xfull j t else -(xfull j (t + 1) - xfull j t)) ∧
      (if r % 2 = 0 then d0 = -(xfull j t + xfull j t) else d1 = -(xfull j (t + 1) + xfull j (t + 1))) := by
    intro j r hr
    let t := r / 2
    have ht : t < k := by omega
    have hstep_odd : (xfull j (t + 1) - xfull j t).val % 2 = 1 := by
      rw [hstep_xfull j t ht]
      split_ifs with hlt
      · exact (W j).hstep_odd t hlt
      · have hlt' : k - 1 - t < N := by omega
        have ho := (W j).hstep_odd (k - 1 - t) hlt'
        rw [DeBruijnEvenPacking.fin_val_neg_of_ne_zero _ (by omega)]; omega
    by_cases hpar : r % 2 = 0
    · have hr2 : r = 2 * t := by omega
      have hb0 : blk j r = xfull j t := by dsimp [blk]; rw [if_pos hpar]
      have hb1 : blk j (r + 1) = -(xfull j t) := by
        dsimp [blk]; rw [if_neg (by omega), show (r + 1) / 2 = t by omega]
      have hb2 : blk j (r + 2) = xfull j (t + 1) := by
        dsimp [blk]; rw [if_pos (by omega), show (r + 2) / 2 = t + 1 by omega]
      have hd0 : blk j (r + 1) - blk j r = -(xfull j t + xfull j t) := by rw [hb1, hb0]; abel
      have hd0_even : (blk j (r + 1) - blk j r).val % 2 = 0 := by
        rw [hd0]
        by_cases hz : xfull j t + xfull j t = 0
        · rw [hz, neg_zero]; simp
        · rw [DeBruijnEvenPacking.fin_val_neg_of_ne_zero _ (fun h => hz (Fin.ext h)), Fin.val_add]
          have : ((xfull j t).val + (xfull j t).val) % k % 2 = 0 := by
            rw [Nat.mod_mod_of_dvd _ ⟨N, by rw [h2N]⟩]; omega
          omega
      refine ⟨by rw [hd0_even, hpar], ?_, ?_⟩
      · rw [if_pos hpar, hb2, hb0]; abel
      · rw [if_pos hpar]; exact hd0
    · have hpar1 : r % 2 = 1 := by omega
      have hb0 : blk j r = -(xfull j t) := by dsimp [blk]; rw [if_neg hpar]
      have hb1 : blk j (r + 1) = xfull j (t + 1) := by
        dsimp [blk]; rw [if_pos (by omega), show (r + 1) / 2 = t + 1 by omega]
      have hb2 : blk j (r + 2) = -(xfull j (t + 1)) := by
        dsimp [blk]; rw [if_neg (by omega), show (r + 2) / 2 = t + 1 by omega]
      have hd0 : blk j (r + 1) - blk j r = xfull j (t + 1) + xfull j t := by rw [hb1, hb0]; abel
      have hd1 : blk j (r + 2) - blk j (r + 1) = -(xfull j (t + 1) + xfull j (t + 1)) := by rw [hb2, hb1]; abel
      have hd0_odd : (blk j (r + 1) - blk j r).val % 2 = 1 := by
        have hdiff_eq : xfull j (t + 1) + xfull j t = (xfull j (t + 1) - xfull j t) + (xfull j t + xfull j t) := by abel
        rw [hd0, hdiff_eq, Fin.val_add, Nat.mod_mod_of_dvd _ ⟨N, by rw [h2N]⟩, Nat.add_mod, hstep_odd]
        have hev : (xfull j t + xfull j t).val % 2 = 0 := by
          rw [Fin.val_add, Nat.mod_mod_of_dvd _ ⟨N, by rw [h2N]⟩]; omega
        omega
      refine ⟨by rw [hd0_odd, hpar1], ?_, ?_⟩
      · rw [if_neg hpar, hb2, hb0]; abel
      · rw [if_neg hpar]; exact hd1
  -- Verify all 6 required properties of `w`!
  refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `w 0 = 0`
    have hm_pos : 0 < k / 4 - 1 := by omega
    simpa using (hw_block ⟨0, hm_pos⟩ 0 (by omega)).trans (hblk_0 _)
  · -- `w 1 = 0`
    have hm_pos : 0 < k / 4 - 1 := by omega
    simpa using (hw_block ⟨0, hm_pos⟩ 1 (by omega)).trans (hblk_1 _)
  · -- `∀ i ≥ (2 * k) * (k / 4 - 1), w i = 0`
    intro i hi; dsimp [w]; rw [dif_neg (by omega)]
  · -- `Set.InjOn (fun i => (d i, d (i + 1))) (Set.Iio ((2 * k) * (k / 4 - 1)))`
    intro i1 hi1 i2 hi2 heq
    change i1 < (2 * k) * (k / 4 - 1) at hi1
    change i2 < (2 * k) * (k / 4 - 1) at hi2
    let j1 : Fin (k / 4 - 1) := ⟨i1 / (2 * k), Nat.div_lt_of_lt_mul hi1⟩
    let j2 : Fin (k / 4 - 1) := ⟨i2 / (2 * k), Nat.div_lt_of_lt_mul hi2⟩
    let r1 := i1 % (2 * k); let r2 := i2 % (2 * k)
    have hr1 : r1 < 2 * k := Nat.mod_lt _ (by omega)
    have hr2 : r2 < 2 * k := Nat.mod_lt _ (by omega)
    have hi1_eq : i1 = (2 * k) * j1.val + r1 := (Nat.div_add_mod i1 (2 * k)).symm
    have hi2_eq : i2 = (2 * k) * j2.val + r2 := (Nat.div_add_mod i2 (2 * k)).symm
    have hpair1 : (w (i1 + 1) - w i1, w (i1 + 1 + 1) - w (i1 + 1)) =
        (blk j1 (r1 + 1) - blk j1 r1, blk j1 (r1 + 2) - blk j1 (r1 + 1)) := by
      rw [hi1_eq, show (2 * k) * j1.val + r1 + 1 = (2 * k) * j1.val + (r1 + 1) by omega,
          show (2 * k) * j1.val + (r1 + 1) + 1 = (2 * k) * j1.val + (r1 + 2) by omega,
          hw_block_ext j1 r1 (by omega), hw_block_ext j1 (r1 + 1) (by omega), hw_block_ext j1 (r1 + 2) (by omega)]
    have hpair2 : (w (i2 + 1) - w i2, w (i2 + 1 + 1) - w (i2 + 1)) =
        (blk j2 (r2 + 1) - blk j2 r2, blk j2 (r2 + 2) - blk j2 (r2 + 1)) := by
      rw [hi2_eq, show (2 * k) * j2.val + r2 + 1 = (2 * k) * j2.val + (r2 + 1) by omega,
          show (2 * k) * j2.val + (r2 + 1) + 1 = (2 * k) * j2.val + (r2 + 2) by omega,
          hw_block_ext j2 r2 (by omega), hw_block_ext j2 (r2 + 1) (by omega), hw_block_ext j2 (r2 + 2) (by omega)]
    change (w (i1 + 1) - w i1, w (i1 + 1 + 1) - w (i1 + 1)) = (w (i2 + 1) - w i2, w (i2 + 1 + 1) - w (i2 + 1)) at heq
    rw [hpair1, hpair2] at heq
    have hd0_eq := congrArg Prod.fst heq
    have hd1_eq := congrArg Prod.snd heq
    dsimp only at hd0_eq hd1_eq
    have ⟨hp1, hsum1, hneg1⟩ := hd_pair_info j1 r1 hr1
    have ⟨hp2, hsum2, hneg2⟩ := hd_pair_info j2 r2 hr2
    -- Same parity of `r1` and `r2`!
    have hpar_eq : r1 % 2 = r2 % 2 := by rw [← hp1, ← hp2, hd0_eq]
    -- Map `(j, r)` to `(j, t_edge : Fin N, b_edge : Bool)` and show `W_inj` applies!
    let edgeOf (j : Fin (k / 4 - 1)) (r : ℕ) (hr : r < 2 * k) : Fin (k / 4 - 1) × Fin (k / 2) × Bool :=
      let t := r / 2
      if hlt : t < N then (j, ⟨t, hlt⟩, r % 2 == 1)
      else (j, ⟨k - 1 - t, by omega⟩, r % 2 == 0)
    have hedge_eval : ∀ (j : Fin (k / 4 - 1)) (r : ℕ) (hr : r < 2 * k),
        let p := edgeOf j r hr
        let val := if p.2.2 then
            (((W p.1).X (p.2.1.val + 1)).val % (k / 2), -((W p.1).X (p.2.1.val + 1) - (W p.1).X p.2.1.val))
          else
            (((W p.1).X p.2.1.val).val % (k / 2), (W p.1).X (p.2.1.val + 1) - (W p.1).X p.2.1.val)
        val = ((if r % 2 = 0 then (xfull j (r / 2)).val % N else (xfull j (r / 2 + 1)).val % N),
               (blk j (r + 1) - blk j r) + (blk j (r + 2) - blk j (r + 1))) := by
      intro j r hr
      have ⟨_, hsum, _⟩ := hd_pair_info j r hr
      dsimp only [edgeOf]
      by_cases hlt : r / 2 < N
      · rw [dif_pos hlt]
        by_cases hpar : r % 2 = 0
        · simp only [show (r % 2 == 1) = false by simp [hpar], Bool.false_eq_true, ↓reduceIte, hpar]
          rw [hsum, if_pos hpar, hstep_xfull j (r / 2) (by omega), if_pos hlt]
          dsimp [xfull]; rw [if_pos (le_of_lt hlt)]
        · simp only [show (r % 2 == 1) = true by simp [show r % 2 = 1 by omega], ↓reduceIte, hpar]
          rw [hsum, if_neg hpar, hstep_xfull j (r / 2) (by omega), if_pos hlt]
          dsimp [xfull]; rw [if_pos (by omega)]
      · rw [dif_neg hlt]
        by_cases hpar : r % 2 = 0
        · simp only [show (r % 2 == 0) = true by simp [hpar], ↓reduceIte, hpar]
          rw [hsum, if_pos hpar, hstep_xfull j (r / 2) (by omega), if_neg hlt]
          dsimp [xfull]
          have heq1 : (k - 1 - r / 2) + 1 = k - r / 2 := by omega
          by_cases hN : r / 2 = N
          · rw [if_pos (by omega), heq1, show k - r / 2 = r / 2 by omega]
          · rw [if_neg (by omega), heq1]
        · simp only [show (r % 2 == 0) = false by simp [hpar], Bool.false_eq_true, ↓reduceIte, hpar]
          rw [hsum, if_neg hpar, hstep_xfull j (r / 2) (by omega), if_neg hlt, neg_neg]
          dsimp [xfull]
          rw [if_neg (by omega), show k - (r / 2 + 1) = k - 1 - r / 2 by omega]
    have hmod_eq : (if r1 % 2 = 0 then (xfull j1 (r1 / 2)).val % N else (xfull j1 (r1 / 2 + 1)).val % N) =
        (if r2 % 2 = 0 then (xfull j2 (r2 / 2)).val % N else (xfull j2 (r2 / 2 + 1)).val % N) := by
      by_cases hpar : r1 % 2 = 0
      · have hpar2 : r2 % 2 = 0 := by omega
        rw [if_pos hpar, if_pos hpar2]
        rw [if_pos hpar] at hneg1; rw [if_pos hpar2] at hneg2
        exact hneg2_modN _ _ (hneg1.symm.trans (hd0_eq.trans hneg2))
      · have hpar2 : r2 % 2 ≠ 0 := by omega
        rw [if_neg hpar, if_neg hpar2]
        rw [if_neg hpar] at hneg1; rw [if_neg hpar2] at hneg2
        exact hneg2_modN _ _ (hneg1.symm.trans (hd1_eq.trans hneg2))
    have hsum_eq : (blk j1 (r1 + 1) - blk j1 r1) + (blk j1 (r1 + 2) - blk j1 (r1 + 1)) =
        (blk j2 (r2 + 1) - blk j2 r2) + (blk j2 (r2 + 2) - blk j2 (r2 + 1)) := by
      rw [hd0_eq, hd1_eq]
    have hedge_eq : edgeOf j1 r1 hr1 = edgeOf j2 r2 hr2 := by
      apply hW_inj; dsimp only
      rw [hedge_eval j1 r1 hr1, hedge_eval j2 r2 hr2, hmod_eq, hsum_eq]
    -- Recover `j1 = j2` and `r1 = r2` from `hedge_eq` and `hpar_eq`!
    dsimp [edgeOf] at hedge_eq
    split_ifs at hedge_eq with h1 h2 h2
    · have hj := congrArg Prod.fst hedge_eq
      have ht := congrArg (fun p => p.2.1.val) hedge_eq
      dsimp at hj ht
      have : r1 = r2 := by omega
      rw [hi1_eq, hi2_eq, hj, this]
    · exfalso; have hb := congrArg (fun p => p.2.2) hedge_eq; dsimp at hb
      rw [hpar_eq] at hb
      have h2' : r2 % 2 = 0 ∨ r2 % 2 = 1 := by omega
      rcases h2' with h | h <;> simp [h] at hb
    · exfalso; have hb := congrArg (fun p => p.2.2) hedge_eq; dsimp at hb
      rw [hpar_eq] at hb
      have h2' : r2 % 2 = 0 ∨ r2 % 2 = 1 := by omega
      rcases h2' with h | h <;> simp [h] at hb
    · have hj := congrArg Prod.fst hedge_eq
      have ht := congrArg (fun p => p.2.1.val) hedge_eq
      dsimp at hj ht
      have : r1 = r2 := by omega
      rw [hi1_eq, hi2_eq, hj, this]
  · -- `∀ i < (2 * k) * (k / 4 - 1), ¬ keepRow (d i + d (i + 1))`
    intro i hi
    let j : Fin (k / 4 - 1) := ⟨i / (2 * k), Nat.div_lt_of_lt_mul hi⟩
    let r := i % (2 * k)
    have hr : r < 2 * k := Nat.mod_lt _ (by omega)
    have hi_eq : i = (2 * k) * j.val + r := (Nat.div_add_mod i (2 * k)).symm
    have hsum_blk : (w (i + 1) - w i) + (w (i + 1 + 1) - w (i + 1)) =
        (blk j (r + 1) - blk j r) + (blk j (r + 2) - blk j (r + 1)) := by
      rw [hi_eq, show (2 * k) * j.val + r + 1 = (2 * k) * j.val + (r + 1) by omega,
          show (2 * k) * j.val + (r + 1) + 1 = (2 * k) * j.val + (r + 2) by omega,
          hw_block_ext j r (by omega), hw_block_ext j (r + 1) (by omega), hw_block_ext j (r + 2) (by omega)]
    rw [hsum_blk]
    have ⟨_, hsum, _⟩ := hd_pair_info j r hr
    rw [hsum, hstep_xfull j (r / 2) (by omega)]
    have hmem : (if r % 2 = 0 then
        if r / 2 < N then (W j).X (r / 2 + 1) - (W j).X (r / 2)
        else -((W j).X (k - 1 - r / 2 + 1) - (W j).X (k - 1 - r / 2))
      else
        -(if r / 2 < N then (W j).X (r / 2 + 1) - (W j).X (r / 2)
          else -((W j).X (k - 1 - r / 2 + 1) - (W j).X (k - 1 - r / 2)))) ∈ DeBruijnEvenPacking.targetEven k := by
      split_ifs with hp hl hl
      · exact (hW_mem j ⟨r / 2, hl⟩).1
      · exact (hW_mem j ⟨k - 1 - r / 2, by omega⟩).2
      · exact (hW_mem j ⟨r / 2, hl⟩).2
      · rw [neg_neg]; exact (hW_mem j ⟨k - 1 - r / 2, by omega⟩).1
    letI : DecidablePred (DeBruijnEvenPacking.keepRowEven k) := Classical.decPred _
    exact (Finset.mem_filter.mp hmem).2
  · -- Block shape: `w o = 0`, `w (o + 1) = 0`, half-block count `+1` (`a ≠ 0`), full-block count `+2` (`∀ a`)!
    intro j hj
    let jf : Fin (k / 4 - 1) := ⟨j, hj⟩
    let o := (2 * k) * j
    have ho0 : w o = 0 := by simpa [o, jf] using (hw_block jf 0 (by omega)).trans (hblk_0 jf)
    have ho1 : w (o + 1) = 0 := by simpa [o, jf] using (hw_block jf 1 (by omega)).trans (hblk_1 jf)
    -- Prove `blk jf` maps `Finset.Icc 2 k` bijectively onto `Finset.univ.erase 0`!
    have hhalf1_nz : ∀ r ∈ Finset.Icc 2 k, blk jf r ≠ 0 := by
      intro r hr; simp only [Finset.mem_Icc] at hr
      dsimp [blk, xfull]
      by_cases hpar : r % 2 = 0
      · rw [if_pos hpar, if_pos (by omega)]
        by_cases hN : r / 2 = N
        · rw [hN, (W jf).hXN]; intro h
          have hv := congrArg Fin.val h
          rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (by omega : k / 2 < k)] at hv; omega
        · exact (W jf).hX_ne0 (r / 2) (by omega) (by omega)
      · rw [if_neg hpar, if_pos (by omega)]
        exact neg_ne_zero.mpr ((W jf).hX_ne0 (r / 2) (by omega) (by omega))
    have hhalf1_inj : Set.InjOn (blk jf) (Finset.Icc 2 k : Set ℕ) := by
      intro r1 hr1 r2 hr2 heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hr1 hr2
      dsimp [blk, xfull] at heq
      by_cases hp1 : r1 % 2 = 0 <;> by_cases hp2 : r2 % 2 = 0
      · rw [if_pos hp1, if_pos hp2, if_pos (by omega), if_pos (by omega)] at heq
        by_cases hN1 : r1 / 2 = N <;> by_cases hN2 : r2 / 2 = N
        · omega
        · exfalso; rw [hN1, (W jf).hXN] at heq; exact (W jf).hX_neN (r2 / 2) (by omega) (by omega) heq.symm
        · exfalso; rw [hN2, (W jf).hXN] at heq; exact (W jf).hX_neN (r1 / 2) (by omega) (by omega) heq
        · have := (W jf).hX_inj (by change r1 / 2 < k / 2; omega) (by change r2 / 2 < k / 2; omega) heq; omega
      · exfalso
        rw [if_pos hp1, if_neg hp2, if_pos (by omega), if_pos (by omega)] at heq
        by_cases hN1 : r1 / 2 = N
        · rw [hN1, (W jf).hXN] at heq
          have := congrArg (-·) heq; rw [neg_neg, hnegN] at this
          exact (W jf).hX_neN (r2 / 2) (by omega) (by omega) this.symm
        · exact (W jf).htrans (r1 / 2) (by omega) (r2 / 2) (by omega) (by omega) (by omega) (eq_neg_iff_add_eq_zero.mp heq)
      · exfalso
        rw [if_neg hp1, if_pos hp2, if_pos (by omega), if_pos (by omega)] at heq
        by_cases hN2 : r2 / 2 = N
        · rw [hN2, (W jf).hXN] at heq
          have := congrArg (-·) heq; rw [neg_neg, hnegN] at this
          exact (W jf).hX_neN (r1 / 2) (by omega) (by omega) this
        · exact (W jf).htrans (r1 / 2) (by omega) (r2 / 2) (by omega) (by omega) (by omega) ((add_comm _ _).trans (eq_neg_iff_add_eq_zero.mp heq.symm))
      · rw [if_neg hp1, if_neg hp2, if_pos (by omega), if_pos (by omega)] at heq
        have := (W jf).hX_inj (by change r1 / 2 < k / 2; omega) (by change r2 / 2 < k / 2; omega) (neg_inj.mp heq); omega
    have hhalf1_img : (Finset.Icc 2 k).image (blk jf) = Finset.univ.erase (0 : Fin k) := by
      apply Finset.eq_of_subset_of_card_le
      · intro a ha; simp only [Finset.mem_image] at ha; obtain ⟨r, hr, rfl⟩ := ha
        exact Finset.mem_erase.mpr ⟨hhalf1_nz r hr, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injOn hhalf1_inj, Nat.card_Icc, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]; omega
    -- Second half: `blk jf (2 * k + 1 - r)` for `r ∈ Icc 2 k` equals `blk jf r` (up to `r = k`: `blk (k+1) = -N = N = blk k`!)
    -- Actually even simpler: directly map `r ∈ Icc (k + 1) (2 * k - 1)` bijectively to `Icc 2 k` via `φ r = 2 * k + 1 - r`?
    -- Wait: check `blk jf (2 * k - r)` vs `blk jf r`!
    -- For `r = 2 * t` (`1 ≤ t < N`): `blk (2 * t) = X t`, and `blk (2 * (k - t)) = X t`!
    -- For `r = 2 * t + 1` (`1 ≤ t < N`): `blk (2 * t + 1) = -X t`, and `blk (2 * (k - t) + 1) = -X t`!
    -- For `r = k = 2 * N`: `blk (2 * N) = X N = N`, and `blk (2 * N + 1) = -X N = -N = N`!
    let ψ (r : ℕ) : ℕ :=
      if r = k then k + 1
      else if r % 2 = 0 then 2 * k - r
      else 2 * k + 2 - r
    have hψ_maps : ∀ r ∈ Finset.Icc 2 k, ψ r ∈ Finset.Icc (k + 1) (2 * k - 1) ∧ blk jf (ψ r) = blk jf r := by
      intro r hr; simp only [Finset.mem_Icc] at hr
      dsimp [ψ]
      by_cases hrk : r = k
      · rw [hrk, if_pos rfl]
        refine ⟨by simp only [Finset.mem_Icc]; omega, ?_⟩
        dsimp [blk, xfull]
        rw [if_neg (by omega : (k + 1) % 2 ≠ 0), if_pos (by omega : k % 2 = 0),
            show (k + 1) / 2 = N by omega, if_pos le_rfl, (W jf).hXN, hnegN]
      · rw [if_neg hrk]
        by_cases hpar : r % 2 = 0
        · rw [if_pos hpar]
          refine ⟨by simp only [Finset.mem_Icc]; omega, ?_⟩
          dsimp [blk, xfull]
          rw [if_pos (by omega), if_pos hpar, if_neg (by omega), if_pos (by omega),
              show k - (2 * k - r) / 2 = r / 2 by omega]
        · rw [if_neg hpar]
          refine ⟨by simp only [Finset.mem_Icc]; omega, ?_⟩
          dsimp [blk, xfull]
          rw [if_neg (by omega), if_neg hpar, if_neg (by omega), if_pos (by omega),
              show k - (2 * k + 2 - r) / 2 = r / 2 by omega]
    have hψ_inj : Set.InjOn ψ (Finset.Icc 2 k : Set ℕ) := by
      intro r1 hr1 r2 hr2 heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hr1 hr2
      dsimp [ψ] at heq
      split_ifs at heq <;> omega
    have hψ_img : (Finset.Icc 2 k).image ψ = Finset.Icc (k + 1) (2 * k - 1) := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; simp only [Finset.mem_image] at hy; obtain ⟨r, hr, rfl⟩ := hy; exact (hψ_maps r hr).1
      · rw [Finset.card_image_of_injOn hψ_inj, Nat.card_Icc, Nat.card_Icc]; omega
    -- Compute counts of `blk jf` on `List.range (k + 1)` and `List.range (2 * k)`!
    have hcnt_Icc : ∀ a : Fin k, a ≠ 0 →
        ((Finset.Icc 2 k).filter (fun r => blk jf r = a)).card = 1 := by
      intro a ha
      have ha_img : a ∈ (Finset.Icc 2 k).image (blk jf) := by rw [hhalf1_img]; exact Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
      obtain ⟨r0, hr0, hr0_eq⟩ := Finset.mem_image.mp ha_img
      have heq : (Finset.Icc 2 k).filter (fun r => blk jf r = a) = {r0} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hr, hba⟩; exact hhalf1_inj hr hr0 (hba.trans hr0_eq.symm)
        · rintro rfl; exact ⟨hr0, hr0_eq⟩
      rw [heq, Finset.card_singleton]
    have hcnt_half1 : ∀ a : Fin k, a ≠ 0 →
        (((List.range (k + 1)).filter (fun r => blk jf r == a)).length : ℤ) = 1 := by
      intro a ha
      have hlen : ((List.range (k + 1)).filter (fun r => blk jf r == a)).length =
          ((Finset.range (k + 1)).filter (fun r => blk jf r = a)).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
        congr 1; ext x; simp [List.mem_filter, List.mem_range]
      rw [hlen]
      have hfeq : (Finset.range (k + 1)).filter (fun r => blk jf r = a) =
          (Finset.Icc 2 k).filter (fun r => blk jf r = a) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨hr, hba⟩
          have hr2 : 2 ≤ r := by
            by_contra hlt; have : r = 0 ∨ r = 1 := by omega
            rcases this with rfl | rfl
            · rw [hblk_0] at hba; exact ha hba.symm
            · rw [hblk_1] at hba; exact ha hba.symm
          exact ⟨⟨hr2, by omega⟩, hba⟩
        · rintro ⟨⟨_, hr⟩, hba⟩; exact ⟨by omega, hba⟩
      rw [hfeq, hcnt_Icc a ha]; norm_num
    have hcnt_half2 : ∀ a : Fin k, a ≠ 0 →
        ((Finset.Icc (k + 1) (2 * k - 1)).filter (fun r => blk jf r = a)).card = 1 := by
      intro a ha
      rw [← hψ_img]
      have heq : ((Finset.Icc 2 k).image ψ).filter (fun y => blk jf y = a) =
          ((Finset.Icc 2 k).filter (fun r => blk jf r = a)).image ψ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨r, hr, rfl⟩, hba⟩; exact ⟨r, ⟨hr, (hψ_maps r hr).2.symm.trans hba⟩, rfl⟩
        · rintro ⟨r, ⟨hr, hba⟩, rfl⟩; exact ⟨⟨r, hr, rfl⟩, (hψ_maps r hr).2.trans hba⟩
      rw [heq, Finset.card_image_of_injOn (hψ_inj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)), hcnt_Icc a ha]
    have hcnt_full : ∀ a : Fin k,
        (((List.range (2 * k)).filter (fun r => blk jf r == a)).length : ℤ) = 2 := by
      intro a
      have hlen : ((List.range (2 * k)).filter (fun r => blk jf r == a)).length =
          ((Finset.range (2 * k)).filter (fun r => blk jf r = a)).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
        congr 1; ext x; simp [List.mem_filter, List.mem_range]
      rw [hlen]
      by_cases ha0 : a = 0
      · subst ha0
        have hfeq : (Finset.range (2 * k)).filter (fun r => blk jf r = 0) = {0, 1} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hr, hb0⟩
            by_contra hnot
            have hr2 : 2 ≤ r := by omega
            by_cases hrk : r ≤ k
            · exact hhalf1_nz r (Finset.mem_Icc.mpr ⟨hr2, hrk⟩) hb0
            · have hmem : r ∈ (Finset.Icc 2 k).image ψ := by
                rw [hψ_img, Finset.mem_Icc]; omega
              obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hmem
              exact hhalf1_nz r' hr' ((hψ_maps r' hr').2.symm.trans hb0)
          · rintro (rfl | rfl)
            · exact ⟨by omega, hblk_0 jf⟩
            · exact ⟨by omega, hblk_1 jf⟩
        rw [hfeq, Finset.card_pair (by omega)]; norm_num
      · have hsplit : (Finset.range (2 * k)).filter (fun r => blk jf r = a) =
            (Finset.Icc 2 k).filter (fun r => blk jf r = a) ∪
            (Finset.Icc (k + 1) (2 * k - 1)).filter (fun r => blk jf r = a) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
          constructor
          · rintro ⟨hr, hba⟩
            have hr2 : 2 ≤ r := by
              by_contra hlt; have : r = 0 ∨ r = 1 := by omega
              rcases this with rfl | rfl
              · rw [hblk_0] at hba; exact ha0 hba.symm
              · rw [hblk_1] at hba; exact ha0 hba.symm
            by_cases hrk : r ≤ k
            · exact Or.inl ⟨⟨hr2, hrk⟩, hba⟩
            · exact Or.inr ⟨⟨by omega, by omega⟩, hba⟩
          · rintro (⟨⟨_, hr⟩, hba⟩ | ⟨⟨_, hr⟩, hba⟩) <;> exact ⟨by omega, hba⟩
        have hdisj : Disjoint ((Finset.Icc 2 k).filter (fun r => blk jf r = a))
            ((Finset.Icc (k + 1) (2 * k - 1)).filter (fun r => blk jf r = a)) := by
          rw [Finset.disjoint_left]; intro r h1 h2
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1
          omega
        rw [hsplit, Finset.card_union_of_disjoint hdisj, hcnt_Icc a ha0, hcnt_half2 a ha0]; norm_num
    refine ⟨ho0, ho1, ?_, ?_⟩
    · intro a ha
      dsimp only
      rw [show o + k + 1 = o + (k + 1) by omega, DeBruijnEvenPacking.count_range_add_even]
      have hfilt : (List.range (k + 1)).filter (fun r => w (o + r) == a) =
          (List.range (k + 1)).filter (fun r => blk jf r == a) := by
        apply List.filter_congr; intro r hr
        rw [List.mem_range] at hr
        rw [show o + r = (2 * k) * jf.val + r from rfl, hw_block jf r (by omega)]
      rw [hfilt, hcnt_half1 a ha]
    · intro a
      dsimp only
      rw [DeBruijnEvenPacking.count_range_add_even]
      have hfilt : (List.range (2 * k)).filter (fun r => w (o + r) == a) =
          (List.range (2 * k)).filter (fun r => blk jf r == a) := by
        apply List.filter_congr; intro r hr
        rw [List.mem_range] at hr
        rw [show o + r = (2 * k) * jf.val + r from rfl, hw_block jf r hr]
      rw [hfilt, hcnt_full a]
