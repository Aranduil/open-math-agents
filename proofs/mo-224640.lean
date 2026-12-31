import OMAStatements.S_mo_224640
import Mathlib
-- Credit: @pankajarm

namespace X149A

open OMA.S_mo_224640 QuotientAddGroup

variable {C : IntCochainComplex} {p n : ℕ}

theorem d_lift (hp : p ≠ 0) {x : C.obj n} {y : C.obj (n + 1)} (hy : C.d n x = p • y) :
    C.d (n + 1) y = p • 0 := by
  rw [smul_zero]; exact C.torsionFree _ p hp _ (by rw [← map_nsmul, ← hy, C.d_comp])

theorem bock_mk {hp : p ≠ 0} (x : C.obj n) (y : C.obj (n + 1)) (hy : C.d n x = p • y) :
    bockstein C p hp n (mk ⟨x, y, hy⟩) = mk ⟨y, 0, d_lift hp hy⟩ :=
  congrArg mk <| Subtype.ext <| sub_eq_zero.mp <| C.torsionFree _ p hp _ <| by
    rw [smul_sub, ← hy, sub_eq_zero]; exact (Classical.choose_spec (⟨y, hy⟩ : ∃ z, C.d n x = p • z)).symm

theorem mk_eq {a b : ModCocycle C p n} (u : C.obj n) (h : a.1 - b.1 = p • u) :
    (mk a : ModCohom C p n) = mk b :=
  eq_iff_sub_mem.2 ⟨0, u, by cases n; exacts [rfl, ⟨0, map_zero _⟩], by rw [zero_add]; exact h⟩

theorem mk_cast {hp : p ≠ 0} {r : ℕ} (h : r = n + 1) {x : ModCocycle C p n} {z : ModCocycle C p r}
    {w : ModCocycle C p (n + 1)} (hl : C.d n x.1 = (h ▸ (p • z.1)) + p • w.1) :
    bockstein C p hp n (mk x) = (h ▸ (mk z : ModCohom C p r)) + mk w := by
  subst h
  exact bock_mk _ _ (hl.trans (smul_add ..).symm)

def c1 (p n : ℕ) : ℤ := if n % 2 = 0 then p else 0

theorem c1_hc (p n : ℕ) : c1 p (n + 1) * c1 p n = 0 := by unfold c1; split_ifs <;> omega

abbrev mkZ {R : Type} [CommRing R] [IsAddTorsionFree R] (c : ℕ → R) (hc : ∀ n, c (n + 1) * c n = 0) :
    IntCochainComplex where
  obj _ := R
  d n := .mulLeft (c n)
  d_comp n x := by simp [← mul_assoc, hc]
  torsionFree _ _ hm _ := (nsmul_eq_zero_iff_right hm).1

section

variable {R : Type} [CommRing R] [IsAddTorsionFree R] {c : ℕ → R} {hc : ∀ n, c (n + 1) * c n = 0}

theorem one_cocyc (hd : ∀ k, (p : R) ∣ c k) (x : R) : x ∈ ModCocycle (mkZ c hc) p n := by
  obtain ⟨k, hk⟩ := hd n
  exact ⟨k * x, by simp [hk, mul_assoc]⟩

theorem cohZ (hd : ∀ k, (p : R) ∣ c k) (x : ModCocycle (mkZ c hc) p n) :
    (mk x : ModCohom (mkZ c hc) p n) = 0 ↔ (p : R) ∣ x.1 := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => mk_eq (b := 0) k (by simp [hk])⟩
  obtain ⟨y, u, hy, h⟩ := (eq_zero_iff _).1 h
  rw [h, nsmul_eq_mul]
  refine dvd_add ?_ (dvd_mul_right _ _)
  cases n with
  | zero => exact hy ▸ dvd_zero _
  | succ k => obtain ⟨w, rfl⟩ := hy; exact (hd k).mul_right _

end

end X149A

open OMA.S_mo_224640 QuotientAddGroup X149A in
theorem OMA.solution : type_of% @OMA.S_mo_224640.main := by
  refine ⟨fun C p hp n => ⟨fun z => ⟨fun h => ?_, ?_⟩, fun z => ⟨fun h => ?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := mk_surjective z
    obtain ⟨y, hy⟩ := x.2
    obtain ⟨_, u, ⟨w, rfl⟩, h⟩ := (eq_zero_iff _).1 ((bock_mk _ _ hy).symm.trans h)
    exact ⟨mk ⟨x.1 - p • w, u, by
      rw [map_sub, map_nsmul, hy, show y = _ from h, smul_add, add_sub_cancel_left, mul_nsmul]⟩,
      mk_eq (-w) (by simp)⟩
  · rintro ⟨⟨x⟩, rfl⟩
    obtain ⟨y, hy⟩ := x.2
    exact (bock_mk _ _ (hy.trans (mul_nsmul ..))).trans (mk_eq (b := 0) y (sub_zero _))
  · obtain ⟨x, rfl⟩ := mk_surjective z
    obtain ⟨_, u, ⟨w, rfl⟩, h⟩ := (eq_zero_iff _).1 h
    have hw : C.d n w = p • (x.1 - p • u) := by
      rw [smul_sub, ← mul_nsmul]; exact eq_sub_of_add_eq h.symm
    exact ⟨_, (bock_mk _ _ hw).trans (mk_eq (-u) (by simp))⟩
  · rintro ⟨⟨y⟩, rfl⟩
    obtain ⟨w, hw⟩ := y.2
    erw [bock_mk _ _ hw]
    exact (eq_zero_iff _).2 ⟨_, 0, ⟨y.1, rfl⟩, by simp [hw]⟩
  · rintro C p hp n ⟨x⟩
    obtain ⟨y, hy⟩ := x.2
    erw [bock_mk _ _ hy]
    exact bock_mk _ _ (d_lift hp hy)
  · rintro A p hp i j ⟨a⟩ ⟨b⟩
    obtain ⟨ua, hua⟩ := a.2
    obtain ⟨ub, hub⟩ := b.2
    erw [bock_mk _ _ hua, bock_mk _ _ hub]
    have hl := A.leibniz a.1 b.1
    rw [hua, hub, show A.mul (p • ua) b.1 = p • A.mul ua b.1 from
      (AddMonoidHom.mk' (A.mul · b.1) (A.mul_add_left · · _)).map_nsmul _ _,
      show A.mul a.1 (p • ub) = p • A.mul a.1 ub from
      (AddMonoidHom.mk' _ (A.mul_add_right a.1)).map_nsmul _ _, ← smul_neg] at hl
    split_ifs at hl ⊢ <;> exact mk_cast _ (by exact hl)
  · intro p hp2 hp
    have h1 : ¬ (p : ℤ) ∣ 1 := by norm_cast; simp; omega
    have hd1 : ∀ k, (p : ℤ) ∣ c1 p k := fun k => by unfold c1; split_ifs <;> simp
    have hbij : ∀ n, n % 2 = 0 → Function.Bijective (bockstein (mkZ (c1 p) (c1_hc p)) p hp n) := by
      refine fun n hn => ⟨(injective_iff_map_eq_zero _).2 fun z h => ?_, fun z => ?_⟩ <;>
        obtain ⟨x, rfl⟩ := mk_surjective z
      · rw [bock_mk x.1 x.1 (by simp [c1, hn])] at h
        exact (cohZ hd1 _).2 ((cohZ hd1 _).1 h :)
      · exact ⟨mk ⟨x.1, one_cocyc hd1 _⟩, bock_mk _ _ (by simp [c1, hn])⟩
    have hne : ∀ n, Nontrivial (ModCohom (mkZ (c1 p) (c1_hc p)) p n) := fun n =>
      ⟨⟨mk ⟨1, one_cocyc hd1 _⟩, 0, fun h => h1 ((cohZ hd1 _).1 h)⟩⟩
    have hsub : ∀ n, Subsingleton (BocksteinCohom (mkZ (c1 p) (c1_hc p)) p hp n) := fun
      | 0 => ⟨fun a b => Subtype.ext ((hbij 0 rfl).1 (Eq.trans a.2 (Eq.symm b.2)))⟩
      | m + 1 => QuotientAddGroup.subsingleton_iff.2 <| (AddSubgroup.eq_top_iff' _).2 fun g => by
        by_cases hm : m % 2 = 0
        · exact (hbij m hm).2 _
        · exact ⟨0, (map_zero _).trans ((hbij (m + 1) (by omega)).1 ((map_zero _).trans (Eq.symm g.2)))⟩
    have hd0 : ∀ k : ℕ, (p : ℤ) ∣ (0 : ℕ → ℤ) k := fun _ => dvd_zero _
    have hz : ∀ n x, bockstein (mkZ (0 : ℕ → ℤ) fun _ => mul_zero _) p hp n x = 0 := fun n z => by
      obtain ⟨x, rfl⟩ := mk_surjective z
      exact bock_mk _ 0 (by simp)
    have hd3 : ∀ k, (p : ℤ × ℤ) ∣ (c1 p k, 0) := fun k => prod_dvd_iff.2 ⟨hd1 k, dvd_zero _⟩
    refine ⟨⟨_, hne 0, hne 1, hbij 0 rfl, hsub⟩, ⟨_, hz, ?_, ?_⟩,
      ⟨mkZ (fun n => (c1 p n, (0 : ℤ))) fun n => Prod.ext (c1_hc p n) (mul_zero _),
        ⟨mk ⟨(1, 0), one_cocyc hd3 _⟩, fun h => ?_⟩, ?_⟩⟩
    · exact (AddSubgroup.nontrivial_iff_exists_ne_zero _).2
        ⟨mk ⟨1, one_cocyc hd0 _⟩, hz 0 _, fun h => h1 ((cohZ hd0 _).1 h)⟩
    · refine ⟨⟨mk ⟨mk ⟨1, one_cocyc hd0 _⟩, hz 1 _⟩, mk 0, fun h => ?_⟩⟩
      obtain ⟨y, hy⟩ := (eq_zero_iff _).1 h
      exact h1 ((cohZ hd0 _).1 (hy.symm.trans (hz 0 y)))
    · exact h1 (prod_dvd_iff.1 ((cohZ hd3 ⟨(1, 0), one_cocyc hd3 _⟩).1
        ((bock_mk _ _ (by simp [c1])).symm.trans h))).1
    · exact (AddSubgroup.nontrivial_iff_exists_ne_zero _).2 ⟨mk ⟨(0, 1), one_cocyc hd3 _⟩,
        bock_mk _ 0 (by simp), fun h => h1 (prod_dvd_iff.1 ((cohZ hd3 _).1 h)).2⟩
