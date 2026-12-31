import OMAStatements.S_mo_424665_c2

open OMA.S_mo_424665_c2
open scoped BigOperators

private theorem cycle_diff (n k : ℕ) [NeZero n] (f : ZMod n → ZMod k)
    (hf : ∀ x, 2 * f x = f (x + 1) + f (x - 1)) (w : ZMod n) :
    ∀ j : ℕ, f (w + j) = f w + (j : ZMod k) * (f (w + 1) - f w) := by
  have hd (x : ZMod n) : f (x + 1 + 1) - f (x + 1) = f (x + 1) - f x := by
    have h := hf (x + 1)
    rw [add_sub_cancel_right] at h
    linear_combination -h
  have step (j : ℕ) :
      f (w + j + 1) - f (w + j) = f (w + 1) - f w := by
    induction j with
    | zero => simp
    | succ j ih =>
      push_cast
      rw [← add_assoc, hd, ih]
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [← add_assoc]
    linear_combination step j + ih

private theorem cycle_spec (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (v w : ZMod n) :
    (∃ f : ZMod n → ZMod k,
      (∀ x : ZMod n, 2 * f x = f (x + 1) + f (x - 1)) ∧ f v ≠ f w) ↔
      ¬ (Nat.gcd n k ∣ (v - w).val) := by
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero k := ⟨by omega⟩
  have hdvd : Nat.gcd n k ∣ n := Nat.gcd_dvd_left n k
  have kdvd : Nat.gcd n k ∣ k := Nat.gcd_dvd_right n k
  have hg : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k (by omega)
  constructor
  · rintro ⟨f, hf, hne⟩ ⟨j, hj⟩
    let s := f (w + 1) - f w
    have hn0 : (n : ZMod k) * s = 0 := by
      have h := cycle_diff n k f hf w n
      simpa [s] using h.symm
    have hg0 : (Nat.gcd n k : ZMod k) * s = 0 := by
      rw [← Int.cast_natCast, Nat.gcd_eq_gcd_ab]
      push_cast
      rw [ZMod.natCast_self, zero_mul, add_zero]
      linear_combination ((n.gcdA k : ℤ) : ZMod k) * hn0
    apply hne
    have h := cycle_diff n k f hf w (v - w).val
    rw [ZMod.natCast_zmod_val] at h
    rw [show w + (v - w) = v by abel] at h
    rw [h, hj, Nat.cast_mul, mul_right_comm, hg0, zero_mul, add_zero]
  · intro h
    let s : ZMod k := (k / Nat.gcd n k : ℕ)
    have hn0 : (n : ZMod k) * s = 0 := by
      obtain ⟨j, hj⟩ := hdvd
      have he : Nat.gcd n k * (k / Nat.gcd n k) = k := Nat.mul_div_cancel' kdvd
      rw [hj, Nat.cast_mul, mul_right_comm, ← Nat.cast_mul, he, ZMod.natCast_self, zero_mul]
    let F : ZMod n →+ ZMod k := ZMod.lift n ⟨AddMonoidHom.mk' (fun x : ℤ => x • s) (fun a b => add_zsmul s a b), by simpa [nsmul_eq_mul] using hn0⟩
    refine ⟨F, fun x => ?_, fun he => h ?_⟩
    · rw [map_add, map_sub]
      ring
    · have hzero : F (v - w) = 0 := by rw [map_sub, he, sub_self]
      have hh : ((v - w).val : ZMod k) * s = 0 := by
        calc
          _ = F (((v - w).val : ℤ) : ZMod n) := by
            dsimp only [F]
            rw [ZMod.lift_coe]
            simp only [AddMonoidHom.mk'_apply, zsmul_eq_mul, Int.cast_natCast]
          _ = 0 := by rw [Int.cast_natCast, ZMod.natCast_zmod_val, hzero]
      change ((v - w).val : ZMod k) * (↑(k / Nat.gcd n k) : ZMod k) = 0 at hh
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hh
      obtain ⟨j, hj⟩ := hh
      conv at hj => rhs; rw [← Nat.mul_div_cancel' kdvd, mul_right_comm]
      exact ⟨j, Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd (by omega) kdvd) hg) hj⟩

private theorem cycle_neighbors (n : ℕ) [NeZero n] (hn : 3 ≤ n) (u : ZMod n) :
    (cycleSimpleGraph n).neighborFinset u = {u + 1, u - 1} := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    have hd : ¬ n ∣ 1 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_zero_iff 1 n).not.mpr hd
  have hp : u + 1 ≠ u := fun h => h1 (by linear_combination h)
  have hm : u - 1 ≠ u := fun h => h1 (by linear_combination -h)
  ext x
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  change (u ≠ x ∧ (x = u + 1 ∨ x = u - 1)) ↔ _
  exact ⟨And.right, fun h => ⟨by rcases h with rfl | rfl <;> exact Ne.symm (by assumption), h⟩⟩

private theorem graph_spec (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k) (v w : V) :
    (∃ f : V → ZMod k, IsHarmonic G k f ∧ f v ≠ f w) ↔
      ¬ ∃ c : V → ZMod k, laplacian G k c = Pi.single v 1 - Pi.single w 1 := by
  classical
  letI : NeZero k := ⟨by omega⟩
  let L : (V → ZMod k) →+ (V → ZMod k) :=
    AddMonoidHom.mk' (laplacian G k) (by
      intro a b
      ext u
      simp only [laplacian, Pi.add_apply, Finset.sum_add_distrib]
      ring)
  let e (u : V) : V → ZMod k := Pi.single u 1
  let D (f c : V → ZMod k) : ZMod k := ∑ u, f u * c u
  have ds (f : V → ZMod k) (u : V) : D f (e u) = f u := by
    simp [D, e, Pi.single_apply, mul_ite]
  have dd (f a b : V → ZMod k) : D f (a - b) = D f a - D f b := by
    simp [D, mul_sub, Finset.sum_sub_distrib]
  have sym (f c : V → ZMod k) : D f (L c) = D (L f) c := by
    have shift : (∑ u, ∑ x ∈ G.neighborFinset u, f u * c x) =
        ∑ u, ∑ x ∈ G.neighborFinset u, f x * c u := by
      simp_rw [G.neighborFinset_eq_filter, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp_rw [G.adj_comm]
    simp only [D, L, AddMonoidHom.mk'_apply, laplacian, mul_sub, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [shift]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    ring
  have harmonic (f : V → ZMod k) : IsHarmonic G k f ↔ L f = 0 := by
    rw [funext_iff]
    exact forall_congr' fun u => sub_eq_zero.symm
  change (∃ f, IsHarmonic G k f ∧ f v ≠ f w) ↔ ¬ ∃ c, L c = e v - e w
  constructor
  · rintro ⟨f, hf, hne⟩ ⟨c, hc⟩
    have h := sym f c
    rw [(harmonic f).1 hf, hc, dd, ds, ds] at h
    exact hne (sub_eq_zero.mp (by simpa [D] using h))
  · intro h
    let Q := (V → ZMod k) ⧸ L.range
    let q : (V → ZMod k) →+ Q := QuotientAddGroup.mk' L.range
    have hq (c : V → ZMod k) : q c = 0 ↔ ∃ a, L a = c :=
      QuotientAddGroup.eq_zero_iff c
    obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.2 (show q (e v - e w) ≠ 0 from
      fun hz => h ((hq _).1 hz))
    let ζ : AddChar (ZMod k) ℂ := AddChar.zmodAddEquiv 1
    have hz : Function.Injective ζ := by
      intro a b hab
      apply AddChar.zmod_injective (n := k)
      apply DFunLike.ext
      intro x
      have hc (t : ZMod k) : AddChar.zmod k t x = AddChar.zmod k 1 (t * x) := by
        simp [AddChar.zmod]
      rw [hc, hc]
      have hh : AddChar.zmod k 1 a = AddChar.zmod k 1 b :=
        Subtype.ext hab
      simpa only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val,
        mul_comm x] using congrArg (fun z : Circle => z ^ x.val) hh
    let C (f : V → ZMod k) : AddChar (V → ZMod k) ℂ :=
      ζ.compAddMonoidHom (AddMonoidHom.mk' (D f) (by
        intro a b
        simp [D, mul_add, Finset.sum_add_distrib]))
    have hC (f c : V → ZMod k) : C f c = ζ (D f c) := rfl
    have hsur : Function.Surjective C := by
      refine ((Fintype.bijective_iff_injective_and_card C).2 ⟨?_, AddChar.card_eq.symm⟩).2
      intro a b hab
      ext u
      have hu := DFunLike.congr_fun hab (e u)
      exact hz (by simpa only [hC, ds] using hu)
    obtain ⟨f, hf⟩ := hsur (χ.compAddMonoidHom q)
    have hrep (c : V → ZMod k) : ζ (D f c) = χ (q c) :=
      DFunLike.congr_fun hf c
    refine ⟨f, (harmonic f).2 ?_, ?_⟩
    · ext u
      have hu := hrep (L (e u))
      rw [sym, ds, (hq _).2 ⟨e u, rfl⟩, AddChar.map_zero_eq_one] at hu
      exact hz (hu.trans ζ.map_zero_eq_one.symm)
    · intro he
      apply hχ
      rw [← hrep, dd, ds, ds, he, sub_self, AddChar.map_zero_eq_one]

theorem OMA.solution : type_of% @OMA.S_mo_424665_c2.main := by
  refine ⟨graph_spec, cycle_spec, ?_, ?_⟩
  · intro n k inst hn f
    have hne (u : ZMod n) : u + 1 ≠ u - 1 := by
      intro h
      have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd (by decide) h2
      omega
    simp only [SimpleGraph.degree, cycle_neighbors n hn, Finset.card_insert_of_notMem
      (fun h => hne _ (Finset.mem_singleton.mp h)), Finset.card_singleton,
      Finset.sum_insert (fun h => hne _ (Finset.mem_singleton.mp h)), Finset.sum_singleton]
    norm_num
  · apply (cycle_spec 3 3 (by decide) (by decide) 0 1).2
    decide
