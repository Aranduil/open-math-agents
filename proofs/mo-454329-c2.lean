import OMAStatements.S_mo_454329_c2
import Mathlib
universe u v
namespace KE
open Finset

theorem uniqueProds_ext {G H : Type*} [Group G] [Group H] (f : G →* H)
    [UniqueProds H] [UniqueProds f.ker] : UniqueProds G where
  uniqueMul_of_nonempty {A B} hA hB := by
    classical
    obtain ⟨a1, ha1, b1, hb1, hu⟩ :=
      UniqueProds.uniqueMul_of_nonempty (hA.image f) (hB.image f)
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ha1
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hb1
    let A' : Finset f.ker := (A.image (fun c => a⁻¹ * c)).subtype (· ∈ f.ker)
    let B' : Finset f.ker := (B.image (fun c => c * b⁻¹)).subtype (· ∈ f.ker)
    have hA' : A'.Nonempty := ⟨1, by simp only [A', mem_subtype, mem_image]; exact ⟨a, ha, by simp⟩⟩
    have hB' : B'.Nonempty := ⟨1, by simp only [B', mem_subtype, mem_image]; exact ⟨b, hb, by simp⟩⟩
    obtain ⟨k, hk, l, hl, hkl⟩ := UniqueProds.uniqueMul_of_nonempty hA' hB'
    simp only [A', B', mem_subtype, mem_image] at hk hl
    obtain ⟨c, hc, hck⟩ := hk
    obtain ⟨d, hd, hdl⟩ := hl
    have hfk : f (k : G) = 1 := k.2
    have hfl : f (l : G) = 1 := l.2
    have ec : c = a * k := by rw [← hck]; group
    have ed : d = l * b := by rw [← hdl]; group
    refine ⟨c, hc, d, hd, ?_⟩
    intro c' d' hc' hd' he
    have h1 := hu (mem_image_of_mem f hc') (mem_image_of_mem f hd') (by
      rw [← map_mul, he, ec, ed]; simp [hfk, hfl])
    have hc1 : a⁻¹ * c' ∈ f.ker := by simp [MonoidHom.mem_ker, h1.1]
    have hd1 : d' * b⁻¹ ∈ f.ker := by simp [MonoidHom.mem_ker, h1.2]
    have h2 := @hkl ⟨_, hc1⟩ ⟨_, hd1⟩
      (by simp only [A', mem_subtype, mem_image]; exact ⟨c', hc', rfl⟩)
      (by simp only [B', mem_subtype, mem_image]; exact ⟨d', hd', rfl⟩)
      (by
        apply Subtype.ext
        change a⁻¹ * c' * (d' * b⁻¹) = k * l
        have : c' * d' = a * k * (l * b) := by rw [he, ec, ed]
        calc a⁻¹ * c' * (d' * b⁻¹) = a⁻¹ * (c' * d') * b⁻¹ := by group
          _ = _ := by rw [this]; group)
    have h3 : a⁻¹ * c' = k := congrArg Subtype.val h2.1
    have h4 : d' * b⁻¹ = l := congrArg Subtype.val h2.2
    exact ⟨by rw [ec, ← h3]; group, by rw [ed, ← h4]; group⟩

theorem units_trivial {G F : Type*} [Group G] [Field F] [UniqueProds G]
    (u : (MonoidAlgebra F G)ˣ) :
    ∃ (g : G) (c : F), c ≠ 0 ∧ (u : MonoidAlgebra F G) = MonoidAlgebra.single g c := by
  classical
  have := UniqueProds.toTwoUniqueProds_of_group (G := G)
  set p : MonoidAlgebra F G := (u : MonoidAlgebra F G) with hpdef
  set q : MonoidAlgebra F G := ((u⁻¹ : (MonoidAlgebra F G)ˣ) : MonoidAlgebra F G)
  have hpq : p * q = 1 := u.mul_inv
  have hp : p ≠ 0 := by rintro h; rw [h, zero_mul] at hpq; exact zero_ne_one hpq
  have hq : q ≠ 0 := by rintro h; rw [h, mul_zero] at hpq; exact zero_ne_one hpq
  have key : ∀ a b, a ∈ p.coeff.support → b ∈ q.coeff.support → UniqueMul p.coeff.support q.coeff.support a b →
      a * b = 1 := by
    intro a b ha hb h
    by_contra hne
    have h1 := MonoidAlgebra.coeff_mul_mul_of_uniqueMul h
    rw [hpq, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hne)] at h1
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb) h1.symm
  have hc : ¬ 1 < #p.coeff.support * #q.coeff.support := by
    intro h
    obtain ⟨x, hx, y, hy, hne, hux, huy⟩ := TwoUniqueProds.uniqueMul_of_one_lt_card h
    rw [mem_product] at hx hy
    have h1 := key _ _ hx.1 hx.2 hux
    have h2 := key _ _ hy.1 hy.2 huy
    have := hux hy.1 hy.2 (h2.trans h1.symm)
    exact hne (Prod.ext this.1.symm this.2.symm)
  have hp1 : 0 < #p.coeff.support := card_pos.mpr (Finsupp.support_nonempty_iff.mpr (fun h => hp (MonoidAlgebra.coeff_eq_zero.mp h)))
  have hq1 : 0 < #q.coeff.support := card_pos.mpr (Finsupp.support_nonempty_iff.mpr (fun h => hq (MonoidAlgebra.coeff_eq_zero.mp h)))
  have : #p.coeff.support = 1 := by nlinarith
  obtain ⟨g, hg, h⟩ := Finsupp.card_support_eq_one.mp this
  exact ⟨g, p.coeff g, hg, MonoidAlgebra.ext (by rw [MonoidAlgebra.coeff_single]; exact h)⟩
end KE
namespace KE
open Module

def TF (G : Type*) [Group G] : Prop := ∀ g : G, g ≠ 1 → ∀ n : ℕ, 0 < n → g ^ n ≠ 1

structure Ext (G V : Type*) [Group G] [AddCommGroup V] where
  i : V → G
  i_add : ∀ m n, i (m + n) = i m * i n
  i_inj : Function.Injective i
  s : G → V →+ V
  hs : ∀ g n, i n * g = g * i (s g n)
  q : G → V
  hq : ∀ g, g * g = i (q g)

namespace Ext
variable {G V : Type*} [Group G] [AddCommGroup V] (E : Ext G V)
include E

theorem i_zero : E.i 0 = 1 := by
  have := E.i_add 0 0
  rw [add_zero] at this
  exact left_eq_mul.mp this

theorem i_neg (n : V) : E.i (-n) = (E.i n)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← E.i_add, neg_add_cancel, E.i_zero]

theorem i_nsmul (n : V) (k : ℕ) : E.i (k • n) = E.i n ^ k := by
  induction k with
  | zero => simp [E.i_zero]
  | succ k ih => rw [succ_nsmul, E.i_add, ih, pow_succ]

theorem i_zsmul (n : V) (k : ℤ) : E.i (k • n) = E.i n ^ k := by
  cases k with
  | ofNat k => simp [E.i_nsmul]
  | negSucc k => rw [negSucc_zsmul, E.i_neg, E.i_nsmul, zpow_negSucc]

theorem comm (m n : V) : E.i m * E.i n = E.i n * E.i m := by
  rw [← E.i_add, ← E.i_add, add_comm]

theorem s_mul (g h : G) (n : V) : E.s (g * h) n = E.s h (E.s g n) := by
  apply E.i_inj
  apply mul_left_cancel (a := g * h)
  rw [← E.hs, ← mul_assoc, E.hs, mul_assoc, E.hs, mul_assoc]

theorem s_i (m n : V) : E.s (E.i m) n = n := by
  apply E.i_inj
  apply mul_left_cancel (a := E.i m)
  rw [← E.hs, E.comm]

theorem s_s (g : G) (n : V) : E.s g (E.s g n) = n := by
  rw [← s_mul, E.hq, s_i]

theorem s_comm (g h : G) (n : V) : E.s g (E.s h n) = E.s h (E.s g n) := by
  have h1 := E.s_s (g * h) n
  rw [s_mul, s_mul] at h1
  have h2 := congrArg (E.s g) (congrArg (E.s h) h1)
  rw [s_s, s_s] at h2
  exact h2.symm ▸ rfl

theorem s_q (g : G) : E.s g (E.q g) = E.q g := by
  apply E.i_inj
  apply mul_left_cancel (a := g)
  rw [← E.hs, ← E.hq, mul_assoc]

theorem q_mul_i (g : G) (n : V) : E.q (g * E.i n) = E.q g + E.s g n + n := by
  apply E.i_inj
  rw [← E.hq, E.i_add, E.i_add, ← E.hq]
  calc g * E.i n * (g * E.i n) = g * (E.i n * g) * E.i n := by group
    _ = _ := by rw [E.hs]; group

theorem q_ne (tf : TF G) {g : G} (hg : g ≠ 1) : E.q g ≠ 0 := by
  intro h
  have := E.hq g
  rw [h, E.i_zero, ← pow_two] at this
  exact tf g hg 2 (by norm_num) this

theorem smul_ne (tf : TF G) {n : V} (hn : n ≠ 0) (k : ℕ) (hk : 0 < k) : k • n ≠ 0 := by
  intro h
  have h1 : E.i n ≠ 1 := fun h => hn (E.i_inj (h.trans E.i_zero.symm))
  apply tf _ h1 k hk
  rw [← E.i_nsmul, h, E.i_zero]

theorem two_ne (tf : TF G) {n : V} (h : n + n = 0) : n = 0 := by
  by_contra hn
  exact E.smul_ne tf hn 2 (by norm_num) (by rw [two_nsmul]; exact h)

theorem ntf (tf : TF G) : IsAddTorsionFree V where
  nsmul_right_injective k hk a b hab := by
    by_contra hne
    apply E.smul_ne tf (sub_ne_zero.mpr hne) k (Nat.pos_of_ne_zero hk)
    rw [nsmul_sub]; exact sub_eq_zero.mpr hab

/-- three eigenvectors are independent -/
theorem indep (tf : TF G) {g h : G} {w u v : V} (hw : w ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (h1 : E.s h w = -w) (h2 : E.s h u = -u) (h3 : E.s h v = v)
    (h4 : E.s g w = w) (h5 : E.s g u = -u) (a b c : ℤ)
    (H : a • w + b • u + c • v = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have := E.ntf tf
  have z : ∀ (k : ℤ) (n : V), n ≠ 0 → k • n + k • n = 0 → k = 0 := by
    intro k n hn hk
    have := E.two_ne tf hk
    exact (smul_eq_zero.mp this).resolve_right hn
  have e1 := congrArg (E.s h) H
  simp only [map_add, map_zsmul, h1, h2, h3, map_zero, smul_neg] at e1
  have hc : c = 0 := z c v hv (by
    have := congrArg₂ (· + ·) H e1
    simp only [add_zero] at this
    rw [← this]; abel)
  subst hc
  simp only [zero_smul, add_zero] at H
  have e2 := congrArg (E.s g) H
  simp only [map_add, map_zsmul, h4, h5, map_zero, smul_neg] at e2
  have ha : a = 0 := z a w hw (by
    have := congrArg₂ (· + ·) H e2
    simp only [add_zero] at this
    rw [← this]; abel)
  subst ha
  simp only [zero_smul, zero_add] at H
  exact ⟨rfl, (smul_eq_zero.mp H).resolve_right hu, rfl⟩

theorem three_le (tf : TF G) [Module.Finite ℤ V] {g h : G} {w u v : V}
    (hw : w ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (h1 : E.s h w = -w) (h2 : E.s h u = -u) (h3 : E.s h v = v)
    (h4 : E.s g w = w) (h5 : E.s g u = -u) : 3 ≤ finrank ℤ V := by
  have : LinearIndependent ℤ ![w, u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro k hk
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk
    obtain ⟨a, b, c⟩ := E.indep tf hw hu hv h1 h2 h3 h4 h5 _ _ _ hk
    intro j; fin_cases j <;> assumption
  simpa using this.fintype_card_le_finrank

/-- In rank at most two there is a nonzero invariant vector. -/
theorem exists_inv (tf : TF G) [Module.Finite ℤ V] (hr : finrank ℤ V ≤ 2) (hV : ∃ n : V, n ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, E.s g v = v := by
  by_contra H
  push Not at H
  have ne1 : ∀ {g : G} {n : V}, E.s g n ≠ n → g ≠ 1 := by
    rintro g n h rfl
    apply h
    have := E.s_i 0 n
    rwa [E.i_zero] at this
  obtain ⟨n, hn⟩ := hV
  obtain ⟨g, hg⟩ := H n hn
  have hqg := E.q_ne tf (ne1 hg)
  obtain ⟨h, hh⟩ := H _ hqg
  have hw : E.q g - E.s h (E.q g) ≠ 0 := sub_ne_zero.mpr (Ne.symm hh)
  have hu : n - E.s g n ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  set w := E.q g - E.s h (E.q g)
  set u := n - E.s g n
  have w1 : E.s h w = -w := by simp only [w, map_sub, s_s]; abel
  have w2 : E.s g w = w := by simp only [w, map_sub]; rw [E.s_comm g h, s_q]
  have u1 : E.s g u = -u := by simp only [u, map_sub, s_s]; abel
  by_cases hc : E.s h u = u
  · have w3 : E.s (g * h) w = -w := by rw [s_mul, w2, w1]
    have u3 : E.s (g * h) u = -u := by rw [s_mul, u1, map_neg, hc]
    have hgh : g * h ≠ 1 := by
      apply ne1 (n := w); rw [w3]; intro h
      exact hw (E.two_ne tf (by nth_rw 1 [← h]; abel))
    have := E.three_le tf hw hu (E.q_ne tf hgh) w3 u3 (E.s_q _) w2 u1
    omega
  · have hu' : u - E.s h u ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    have := E.three_le tf hw hu' (E.q_ne tf (ne1 hh)) w1
      (by simp only [map_sub, s_s]; abel) (E.s_q _) w2
      (by simp only [map_sub]; rw [E.s_comm g h, u1, map_neg]; abel)
    omega

end Ext
end KE
namespace KE
open Module
namespace Ext

def iHom {G V : Type*} [Group G] [AddCommGroup V] (E : Ext G V) : Multiplicative V →* G where
  toFun n := E.i n.toAdd
  map_one' := E.i_zero
  map_mul' _ _ := E.i_add _ _

theorem exists_hom {G V : Type*} [Group G] [AddCommGroup V] (E : Ext G V) (tf : TF G)
    [Module.Finite ℤ V] [E.iHom.range.FiniteIndex]
    {v : V} (hv : v ≠ 0) (hinv : ∀ g, E.s g v = v) :
    ∃ f : G →* Multiplicative ℤ, ∀ k : ℤ, f (E.i (k • v)) = 1 → k = 0 := by
  have := E.ntf tf
  have : ∃ φ : V →ₗ[ℤ] ℤ, φ v ≠ 0 := by
    let b := Module.Free.chooseBasis ℤ V
    by_contra H
    push Not at H
    apply hv
    apply b.repr.map_eq_zero_iff.mp
    ext j
    exact H (b.coord j)
  obtain ⟨φ, hφ⟩ := this
  have hinj : Function.Injective E.iHom := fun a b h => E.i_inj h
  let e := MonoidHom.ofInjective hinj
  let ϕ : E.iHom.range →* Multiplicative ℤ :=
    (AddMonoidHom.toMultiplicative φ.toAddMonoidHom).comp e.symm.toMonoidHom
  have hϕ : ∀ (n : V) (h : E.i n ∈ E.iHom.range), ϕ ⟨E.i n, h⟩ = Multiplicative.ofAdd (φ n) := by
    intro n h
    have : e.symm ⟨E.i n, h⟩ = Multiplicative.ofAdd n := by
      rw [MulEquiv.symm_apply_eq]; rfl
    change Multiplicative.ofAdd (φ (e.symm ⟨E.i n, h⟩).toAdd) = _
    rw [this]; rfl
  have hcen : ∀ g : G, E.i v * g = g * E.i v := fun g => by rw [E.hs, hinv]
  have key : MonoidHom.transfer ϕ (E.i v) = Multiplicative.ofAdd (E.iHom.range.index • φ v) := by
    rw [MonoidHom.transfer_eq_pow]
    · have h1 : E.i v ^ E.iHom.range.index = E.i (E.iHom.range.index • v) := (E.i_nsmul _ _).symm
      have h2 := hϕ (E.iHom.range.index • v) ⟨Multiplicative.ofAdd _, rfl⟩
      rw [map_nsmul] at h2
      rw [← h2]
      congr 1
      exact Subtype.ext h1
    · intro k g _
      have : Commute (E.i v) g := hcen g
      rw [mul_assoc, (this.pow_left k).eq, inv_mul_cancel_left]
  refine ⟨MonoidHom.transfer ϕ, fun k hk => ?_⟩
  rw [E.i_zsmul, map_zpow, key, ← ofAdd_zsmul, ofAdd_eq_one, smul_eq_mul] at hk
  have h0 : E.iHom.range.index • φ v ≠ 0 :=
    smul_ne_zero (Subgroup.FiniteIndex.index_ne_zero) hφ
  exact (mul_eq_zero.mp hk).resolve_right h0

variable {G V : Type*} [Group G] [AddCommGroup V]

def kerV (E : Ext G V) (f : G →* Multiplicative ℤ) : AddSubgroup V where
  carrier := {n | f (E.i n) = 1}
  zero_mem' := by simp [E.i_zero]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [E.i_add, map_mul, ha, hb, one_mul]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [E.i_neg, map_inv, ha, inv_one]

theorem f_s (E : Ext G V) (f : G →* Multiplicative ℤ) (g : G) (n : V) :
    f (E.i (E.s g n)) = f (E.i n) := by
  have := congrArg f (E.hs g n)
  rw [map_mul, map_mul, mul_comm] at this
  exact (mul_left_cancel this).symm

def kerExt (E : Ext G V) (f : G →* Multiplicative ℤ) : Ext f.ker (E.kerV f) where
  i n := ⟨E.i n, n.2⟩
  i_add m n := Subtype.ext (E.i_add _ _)
  i_inj m n h := Subtype.ext (E.i_inj (congrArg Subtype.val h))
  s g := ((E.s g).comp (E.kerV f).subtype).codRestrict (E.kerV f) (fun n => by
    change f (E.i (E.s g n)) = 1
    rw [f_s]; exact n.2)
  hs g n := Subtype.ext (E.hs _ _)
  q g := ⟨E.q g, by
    change f (E.i (E.q g)) = 1
    rw [← E.hq, map_mul, show f g = 1 from g.2, one_mul]⟩
  hq g := Subtype.ext (E.hq _)

theorem kerExt_range (E : Ext G V) (f : G →* Multiplicative ℤ) :
    (E.kerExt f).iHom.range = E.iHom.range.subgroupOf f.ker := by
  ext ⟨g, hg⟩
  rw [Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨Multiplicative.ofAdd (n.toAdd : V), congrArg Subtype.val hn⟩
  · rintro ⟨n, hn⟩
    change E.i n.toAdd = g at hn
    exact ⟨Multiplicative.ofAdd (⟨n.toAdd, by
      change f (E.i n.toAdd) = 1
      rw [hn]; exact hg⟩ : E.kerV f), Subtype.ext hn⟩

theorem ker_finite (E : Ext G V) (f : G →* Multiplicative ℤ) [Module.Finite ℤ V] :
    Module.Finite ℤ (E.kerV f) :=
  Module.Finite.of_injective (E.kerV f).subtype.toIntLinearMap Subtype.val_injective

theorem ker_finrank (E : Ext G V) (tf : TF G) (f : G →* Multiplicative ℤ) [Module.Finite ℤ V]
    (v : V) (hf : ∀ k : ℤ, f (E.i (k • v)) = 1 → k = 0) :
    finrank ℤ (E.kerV f) + 1 ≤ finrank ℤ V := by
  have := E.ntf tf
  have := E.ker_finite f
  let L : (E.kerV f × ℤ) →ₗ[ℤ] V :=
    LinearMap.coprod (E.kerV f).subtype.toIntLinearMap (LinearMap.toSpanSingleton ℤ V v)
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨n, k⟩ h
    have h' : (n : V) + k • v = 0 := by simpa [L] using h
    have hn : f (E.i n) = 1 := n.2
    have hk : k = 0 := by
      apply hf
      have := congrArg f (congrArg E.i h')
      rwa [E.i_add, map_mul, hn, one_mul, E.i_zero, map_one] at this
    subst hk
    have : (n : V) = 0 := by simpa using h'
    exact Prod.ext (Subtype.ext this) rfl
  have := LinearMap.finrank_le_finrank_of_injective hL
  rwa [finrank_prod, finrank_self] at this

theorem tf_ker (tf : TF G) (f : G →* Multiplicative ℤ) : TF f.ker := by
  intro g hg n hn h
  exact tf g (fun h => hg (Subtype.ext h)) n hn (congrArg Subtype.val h)

end Ext

theorem up_le_two (r : ℕ) (hr : r ≤ 2) : ∀ {G : Type u} {V : Type v} [Group G] [AddCommGroup V]
    (E : Ext G V) (_ : TF G) [Module.Finite ℤ V] [E.iHom.range.FiniteIndex],
    finrank ℤ V = r → UniqueProds G := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro G V _ _ E tf _ _ hV
  by_cases h0 : ∃ n : V, n ≠ 0
  · obtain ⟨v, hv, hinv⟩ := E.exists_inv tf (by omega) h0
    obtain ⟨f, hf⟩ := E.exists_hom tf hv hinv
    have h1 := E.ker_finrank tf f v hf
    have := E.ker_finite f
    have : (E.kerExt f).iHom.range.FiniteIndex := by rw [E.kerExt_range]; infer_instance
    have := ih _ (by omega) (by omega) (E.kerExt f) (Ext.tf_ker tf f) rfl
    exact uniqueProds_ext f
  · push Not at h0
    have : Subsingleton G := by
      constructor
      have : ∀ g : G, g = 1 := by
        intro g
        by_contra hg
        exact E.q_ne tf hg (h0 _)
      intro a b; rw [this a, this b]
    constructor
    rintro A B ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a, ha, b, hb, UniqueMul.of_subsingleton⟩

/-- rank three with a nonzero invariant vector -/
theorem up_three {G : Type u} {V : Type v} [Group G] [AddCommGroup V]
    (E : Ext G V) (tf : TF G) [Module.Finite ℤ V] [E.iHom.range.FiniteIndex]
    (hV : finrank ℤ V = 3) {v : V} (hv : v ≠ 0) (hinv : ∀ g, E.s g v = v) : UniqueProds G := by
  obtain ⟨f, hf⟩ := E.exists_hom tf hv hinv
  have h1 := E.ker_finrank tf f v hf
  have := E.ker_finite f
  have : (E.kerExt f).iHom.range.FiniteIndex := by rw [E.kerExt_range]; infer_instance
  have := up_le_two _ (by omega) (E.kerExt f) (Ext.tf_ker tf f) rfl
  exact uniqueProds_ext f
end KE
namespace KE
section nf
variable {H : Type*} [Group H] {a b : H}

/-- translation part -/
def T (a b : H) (p q r : ℤ) : H := (a * a) ^ p * (b * b) ^ q * (a * b * (a * b)) ^ r

theorem hAb (h1 : b⁻¹ * a ^ 2 * b = (a ^ 2)⁻¹) : a * a * b = b * (a * a)⁻¹ := by
  rw [← pow_two, ← h1]; group

theorem hBa (h2 : a⁻¹ * b ^ 2 * a = (b ^ 2)⁻¹) : b * b * a = a * (b * b)⁻¹ := by
  rw [← pow_two, ← h2]; group

theorem hAB (h1 : b⁻¹ * a ^ 2 * b = (a ^ 2)⁻¹) : Commute (a * a) (b * b) := by
  have h := hAb h1
  have h' : (a * a)⁻¹ * b = b * (a * a) := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h]; group
  change a * a * (b * b) = b * b * (a * a)
  calc a * a * (b * b) = a * a * b * b := by group
    _ = b * ((a * a)⁻¹ * b) := by rw [h]; group
    _ = _ := by rw [h']; group

theorem hbAb (h1 : b⁻¹ * a ^ 2 * b = (a ^ 2)⁻¹) : b * (a * a) * b = b * b * (a * a)⁻¹ := by
  rw [mul_assoc, hAb h1]; group

theorem hCa (h1 : b⁻¹ * a ^ 2 * b = (a ^ 2)⁻¹) (h2 : a⁻¹ * b ^ 2 * a = (b ^ 2)⁻¹) :
    a * b * (a * b) * a = a * (a * b * (a * b))⁻¹ := by
  have h3 : a * (b * b) = (b * b)⁻¹ * a := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hBa h2]; group
  have : b * a * (b * a) * (a * b * (a * b)) = 1 := by
    calc b * a * (b * a) * (a * b * (a * b)) = b * a * (b * (a * a) * b) * a * b := by group
      _ = b * (a * (b * b)) * (a * a)⁻¹ * a * b := by rw [hbAb h1]; group
      _ = 1 := by rw [h3]; group
  calc a * b * (a * b) * a = a * (b * a * (b * a)) := by group
    _ = _ := by rw [eq_inv_of_mul_eq_one_left this]

theorem hCb (h1 : b⁻¹ * a ^ 2 * b = (a ^ 2)⁻¹) (h2 : a⁻¹ * b ^ 2 * a = (b ^ 2)⁻¹) :
    a * b * (a * b) * b = b * (a * b * (a * b))⁻¹ := by
  have h3 : a * (b * b) = (b * b)⁻¹ * a := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hBa h2]; group
  have : (a * b * (a * b)) * (b⁻¹ * (a * b * (a * b) * b)) = 1 := by
    calc (a * b * (a * b)) * (b⁻¹ * (a * b * (a * b) * b))
        = a * (b * (a * a) * b) * a * (b * b) := by group
      _ = a * (b * b) * (a * a)⁻¹ * a * (b * b) := by rw [hbAb h1]; group
      _ = 1 := by rw [h3]; group
  rw [← eq_inv_of_mul_eq_one_right this]; group

theorem conj_z {g u v : H} (h : u * g = g * v) (k : ℤ) : u ^ k * g = g * v ^ k := by
  have : v = g⁻¹ * u * g⁻¹⁻¹ := by rw [inv_inv, mul_assoc, h]; group
  rw [this, conj_zpow]; group

variable (h1 : b⁻¹ * a ^ 2 * b = (a ^ 2)⁻¹) (h2 : a⁻¹ * b ^ 2 * a = (b ^ 2)⁻¹)
include h1 h2

theorem T_a (p q r : ℤ) : T a b p q r * a = a * T a b p (-q) (-r) := by
  have e1 := conj_z (g := a) (u := a * a) (v := a * a) (by group) p
  have e2 := conj_z (hBa h2) q
  have e3 := conj_z (hCa h1 h2) r
  unfold T
  rw [mul_assoc, e3, ← mul_assoc, mul_assoc _ _ a, e2, ← mul_assoc, e1, inv_zpow', inv_zpow']
  group

theorem T_b (p q r : ℤ) : T a b p q r * b = b * T a b (-p) q (-r) := by
  have e1 := conj_z (hAb h1) p
  have e2 := conj_z (g := b) (u := b * b) (v := b * b) (by group) q
  have e3 := conj_z (hCb h1 h2) r
  unfold T
  rw [mul_assoc, e3, ← mul_assoc, mul_assoc _ _ b, e2, ← mul_assoc, e1, inv_zpow', inv_zpow']
  group

theorem T_mul (p q r p' q' r' : ℤ) :
    T a b p q r * T a b p' q' r' = T a b (p + p') (q + q') (r + r') := by
  have cAB := hAB h1
  have cAC : Commute (a * b * (a * b)) (a * a) := by
    change _ * (a * a) = _
    rw [← mul_assoc, hCa h1 h2, mul_assoc]
    have := conj_z (hCa h1 h2) (-1)
    simp only [zpow_neg_one, inv_inv] at this
    rw [this]; group
  have cBC : Commute (a * b * (a * b)) (b * b) := by
    change _ * (b * b) = _
    rw [← mul_assoc, hCb h1 h2, mul_assoc]
    have := conj_z (hCb h1 h2) (-1)
    simp only [zpow_neg_one, inv_inv] at this
    rw [this]; group
  unfold T
  rw [zpow_add, zpow_add, zpow_add]
  have c1 := (cAC.zpow_zpow r p').eq
  have c2 := (cBC.zpow_zpow r q').eq
  have c3 := (cAB.zpow_zpow p' q).eq
  generalize (a * a) ^ p = A at *
  generalize (a * a) ^ p' = A' at *
  generalize (b * b) ^ q = B at *
  generalize (b * b) ^ q' = B' at *
  generalize (a * b * (a * b)) ^ r = C at *
  generalize (a * b * (a * b)) ^ r' = C' at *
  calc A * B * C * (A' * B' * C') = A * B * (C * A') * B' * C' := by group
    _ = A * (B * A') * (C * B') * C' := by rw [c1]; group
    _ = _ := by rw [c2, ← c3]; group

theorem ba_eq : b * a = a * b * T a b 1 (-1) (-1) := by
  have e : T a b 1 (-1) (-1) = T a b 0 0 (-1) * T a b 1 (-1) 0 := by rw [T_mul h1 h2]; simp
  have h3 : a * (b * b)⁻¹ = b * b * a := (hBa h2).symm
  rw [e]
  unfold T
  calc b * a = b⁻¹ * (b * b * a) := by group
    _ = b⁻¹ * (a * (b * b)⁻¹) := by rw [h3]
    _ = _ := by group

/-- normal form -/
theorem nf (g : H) (hg : g ∈ Subgroup.closure {a, b}) :
    ∃ w, (w = 1 ∨ w = a ∨ w = b ∨ w = a * b) ∧ ∃ p q r, g = w * T a b p q r := by
  have T0 : T a b 0 0 0 = 1 := by simp [T]
  have aa : a * a = T a b 1 0 0 := by simp [T]
  have bb : b * b = T a b 0 1 0 := by simp [T]
  have ai : a⁻¹ = a * T a b (-1) 0 0 := by simp [T]
  have bi : b⁻¹ = b * T a b 0 (-1) 0 := by simp [T]
  have Ta := T_a h1 h2
  have Tb := T_b h1 h2
  have TT := T_mul h1 h2
  have ba := ba_eq h1 h2
  have La : ∀ w, (w = 1 ∨ w = a ∨ w = b ∨ w = a * b) → ∃ w', (w' = 1 ∨ w' = a ∨ w' = b ∨ w' = a * b)
      ∧ ∃ p q r, a * w = w' * T a b p q r := by
    rintro w (rfl | rfl | rfl | rfl)
    · exact ⟨a, by simp, 0, 0, 0, by rw [T0]⟩
    · exact ⟨1, by simp, 1, 0, 0, by rw [← aa, one_mul]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), 0, 0, 0, by rw [T0, mul_one]⟩
    · exact ⟨b, by simp, _, _, _, by rw [← mul_assoc, aa, Tb]⟩
  have Lb : ∀ w, (w = 1 ∨ w = a ∨ w = b ∨ w = a * b) → ∃ w', (w' = 1 ∨ w' = a ∨ w' = b ∨ w' = a * b)
      ∧ ∃ p q r, b * w = w' * T a b p q r := by
    rintro w (rfl | rfl | rfl | rfl)
    · exact ⟨b, by simp, 0, 0, 0, by rw [T0]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), _, _, _, ba⟩
    · exact ⟨1, by simp, 0, 1, 0, by rw [← bb, one_mul]⟩
    · exact ⟨a, by simp, _, _, _, by
        rw [← mul_assoc, ba, mul_assoc, Tb, ← mul_assoc, mul_assoc a b b, bb, mul_assoc, TT]⟩
  have LT : ∀ p q r w, (w = 1 ∨ w = a ∨ w = b ∨ w = a * b) →
      ∃ p' q' r', T a b p q r * w = w * T a b p' q' r' := by
    rintro p q r w (rfl | rfl | rfl | rfl)
    · exact ⟨p, q, r, by simp⟩
    · exact ⟨_, _, _, Ta _ _ _⟩
    · exact ⟨_, _, _, Tb _ _ _⟩
    · exact ⟨_, _, _, by rw [← mul_assoc, Ta, mul_assoc, Tb, ← mul_assoc]⟩
  -- left multiplication by a generator followed by a translation
  have step : ∀ c, (∀ w, (w = 1 ∨ w = a ∨ w = b ∨ w = a * b) →
      ∃ w', (w' = 1 ∨ w' = a ∨ w' = b ∨ w' = a * b) ∧ ∃ p q r, c * w = w' * T a b p q r) →
      ∀ s t u, ∀ x, (∃ w, (w = 1 ∨ w = a ∨ w = b ∨ w = a * b) ∧ ∃ p q r, x = w * T a b p q r) →
      ∃ w, (w = 1 ∨ w = a ∨ w = b ∨ w = a * b) ∧ ∃ p q r, c * T a b s t u * x = w * T a b p q r := by
    rintro c hc s t u x ⟨w, hw, p, q, r, rfl⟩
    obtain ⟨p', q', r', e1⟩ := LT s t u w hw
    obtain ⟨w', hw', p2, q2, r2, e2⟩ := hc w hw
    exact ⟨w', hw', _, _, _, by
      rw [← mul_assoc, mul_assoc c, e1, ← mul_assoc c, e2, mul_assoc w', TT, mul_assoc w', TT]⟩
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨1, by simp, 0, 0, 0, by simp [T0]⟩
  | mul_left x hx y _ ih =>
    rcases hx with rfl | rfl
    · simpa [T0] using step _ La 0 0 0 y ih
    · simpa [T0] using step _ Lb 0 0 0 y ih
  | inv_mul_cancel x hx y _ ih =>
    rcases hx with rfl | rfl
    · have := step _ La (-1) 0 0 y ih
      rwa [← ai] at this
    · have := step _ Lb 0 (-1) 0 y ih
      rwa [← bi] at this
end nf
end KE
namespace KE
open Module
namespace Ext
variable {G V : Type*} [Group G] [AddCommGroup V] (E : Ext G V)
include E

theorem s_mul_i (g : G) (m n : V) : E.s (g * E.i m) n = E.s g n := by rw [s_mul, s_i]

/-- a fixed lattice is cyclic, once two further independent directions are known -/
theorem cyclic (tf : TF G) [Module.Finite ℤ V] (hr : finrank ℤ V ≤ 3) {g h : G} {l u v : V}
    (hl : l ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (l1 : E.s h l = l) (_hLw : ∀ n, E.s h n = n → E.s g n = -n)
    (h1 : E.s h u = -u) (h2 : E.s h v = -v) (h3 : E.s g u = u) (h4 : E.s g v = -v) :
    ∃ l0 : V, l0 ≠ 0 ∧ E.s h l0 = l0 ∧ ∀ n, E.s h n = n → ∃ c : ℤ, n = c • l0 := by
  have := E.ntf tf
  let L : AddSubgroup V := (E.s h).eqLocus (AddMonoidHom.id V)
  have hmem : ∀ n, n ∈ L ↔ E.s h n = n := fun n => Iff.rfl
  have : Module.Finite ℤ L :=
    Module.Finite.of_injective L.subtype.toIntLinearMap Subtype.val_injective
  let F : (L × ℤ × ℤ) →ₗ[ℤ] V :=
    LinearMap.coprod L.subtype.toIntLinearMap
      (LinearMap.coprod (LinearMap.toSpanSingleton ℤ V u) (LinearMap.toSpanSingleton ℤ V v))
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨n, a, b⟩ H
    have H' : (n : V) + (a • u + b • v) = 0 := by simpa [F] using H
    by_cases hn : (n : V) = 0
    · have hz : (0 : ℤ) • l + a • u + b • v = 0 := by
        rw [hn] at H'; simpa using H'
      have e2 := congrArg (E.s g) H'
      rw [hn] at H' e2
      simp only [map_add, map_zsmul, h3, h4, map_zero, zero_add, smul_neg] at H' e2
      have ha : a • u = 0 := E.two_ne tf (by
        have := congrArg₂ (· + ·) H' e2
        simp only [add_zero] at this
        rw [← this]; abel)
      rw [ha, zero_add] at H'
      have ha' := (smul_eq_zero.mp ha).resolve_right hu
      have hb' := (smul_eq_zero.mp H').resolve_right hv
      exact Prod.ext (Subtype.ext hn) (Prod.ext ha' hb')
    · exfalso
      have hns : E.s h (n : V) = n := n.2
      have e2 := congrArg (E.s h) H'
      simp only [map_add, map_zsmul, h1, h2, map_zero, smul_neg, hns] at e2
      apply hn
      apply E.two_ne tf
      have := congrArg₂ (· + ·) H' e2
      simp only [add_zero] at this
      rw [← this]; abel
  have h5 := LinearMap.finrank_le_finrank_of_injective hF
  rw [finrank_prod, finrank_prod, finrank_self] at h5
  have : Nontrivial L := ⟨⟨l, l1⟩, 0, fun h => hl (congrArg Subtype.val h)⟩
  have h6 : 0 < finrank ℤ L := finrank_pos
  have h7 : finrank ℤ L = 1 := by omega
  obtain ⟨l0, h0, hc⟩ := finrank_eq_one_iff'.mp h7
  refine ⟨l0, fun h => h0 (Subtype.ext h), l0.2, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := hc ⟨n, hn⟩
  exact ⟨c, by simpa using (congrArg Subtype.val hc).symm⟩

/-- torsion-freeness of the coset forces an odd square and an even norm -/
theorem axis {g : G} (hg : ∀ n, g * E.i n ≠ 1) {l : V} (l1 : E.s g l = l)
    (hc : ∀ n, E.s g n = n → ∃ c : ℤ, n = c • l) (tf : TF G) :
    (∃ t : ℤ, E.q g = (2 * t + 1) • l) ∧ ∀ n, ∃ c : ℤ, n + E.s g n = (2 * c) • l := by
  have key : ∀ n, E.q g + E.s g n + n ≠ 0 := by
    intro n h
    rw [← E.q_mul_i] at h
    exact E.q_ne tf (hg n) h
  obtain ⟨m, hm⟩ := hc _ (E.s_q g)
  have hodd : ∃ t : ℤ, m = 2 * t + 1 := by
    rcases Int.even_or_odd' m with ⟨t, ht | ht⟩
    · exfalso
      apply key (-(t • l))
      rw [map_neg, map_zsmul, l1, hm, ht, two_mul, add_smul]; abel
    · exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hodd
  refine ⟨⟨t, by rw [hm, ht]⟩, fun n => ?_⟩
  obtain ⟨k, hk⟩ := hc (n + E.s g n) (by rw [map_add, s_s, add_comm])
  rcases Int.even_or_odd' k with ⟨c, hc | hc⟩
  · exact ⟨c, by rw [hk, hc]⟩
  · exfalso
    apply key (-n + (c - t) • l)
    rw [map_add, map_neg, map_zsmul, l1]
    have : E.s g n = k • l - n := by rw [← hk]; abel
    rw [this, hm, ht, hc]
    module

structure Good (x y : G) : Prop where
  nx : ∀ n, x * E.i n ≠ 1
  ny : ∀ n, y * E.i n ≠ 1
  nz : ∀ n, x * y * E.i n ≠ 1
  all : ∀ g, ∃ n, g = E.i n ∨ g = x * E.i n ∨ g = y * E.i n ∨ g = x * y * E.i n
  fixed : ∀ n, E.s x n = n → E.s y n = n → n = 0

variable {E}
theorem Good.xy {x y : G} (H : E.Good x y) {n : V} (h : E.s x n = n) : E.s y n = -n := by
  have := H.fixed (n + E.s y n) (by rw [map_add, E.s_comm x y, h]) (by rw [map_add, E.s_s, add_comm])
  exact eq_neg_of_add_eq_zero_right this

theorem Good.yx {x y : G} (H : E.Good x y) {n : V} (h : E.s y n = n) : E.s x n = -n := by
  have := H.fixed (n + E.s x n) (by rw [map_add, E.s_s, add_comm]) (by rw [map_add, E.s_comm y x, h])
  exact eq_neg_of_add_eq_zero_right this

theorem Good.zz {x y : G} (H : E.Good x y) {n : V} (h : E.s (x * y) n = n) :
    E.s x n = -n ∧ E.s y n = -n := by
  have e : E.s y n = E.s x n := by
    have := congrArg (E.s y) h
    rw [E.s_mul, E.s_s] at this; exact this.symm
  have := H.fixed (n + E.s x n) (by rw [map_add, E.s_s, add_comm])
    (by rw [map_add, ← E.s_comm x y, e, E.s_s, add_comm])
  have h' := eq_neg_of_add_eq_zero_right this
  exact ⟨h', e.trans h'⟩

theorem Good.norm {x y : G} (H : E.Good x y) (n : V) :
    n + n = (n + E.s x n) + (n + E.s y n) + (n + E.s (x * y) n) := by
  have := H.fixed (n + E.s x n + E.s y n + E.s (x * y) n)
    (by simp only [map_add, E.s_mul, E.s_s, E.s_comm x y]; abel)
    (by simp only [map_add, E.s_mul, E.s_s, E.s_comm y x]; abel)
  calc n + n = n + n + 0 := by abel
    _ = _ := by rw [← this]; abel

theorem Good.adjust {x y : G} (H : E.Good x y) (m n : V) : E.Good (x * E.i m) (y * E.i n) := by
  have e : ∀ k, x * E.i m * (y * E.i n) * E.i k = x * y * E.i (E.s y m + n + k) := by
    intro k
    rw [E.i_add, E.i_add]
    calc x * E.i m * (y * E.i n) * E.i k = x * (E.i m * y) * E.i n * E.i k := by group
      _ = _ := by rw [E.hs]; group
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun g => ?_, fun k => ?_⟩
  · rw [mul_assoc, ← E.i_add]; exact H.nx _
  · rw [mul_assoc, ← E.i_add]; exact H.ny _
  · rw [e]; exact H.nz _
  · obtain ⟨k, h | h | h | h⟩ := H.all g
    · exact ⟨k, Or.inl h⟩
    · exact ⟨-m + k, Or.inr (Or.inl (by rw [h, E.i_add, E.i_neg]; group))⟩
    · exact ⟨-n + k, Or.inr (Or.inr (Or.inl (by rw [h, E.i_add, E.i_neg]; group)))⟩
    · exact ⟨-(E.s y m + n) + k, Or.inr (Or.inr (Or.inr (by rw [h, e]; congr 2; abel)))⟩
  · rw [E.s_mul_i, E.s_mul_i]; exact H.fixed k

/-- the adapted generators -/
theorem Good.exists_adapted {x y : G} (H : E.Good x y) (tf : TF G) [Module.Finite ℤ V]
    (hr : finrank ℤ V ≤ 3) : ∃ x y : G, E.Good x y ∧
      ∀ n, ∃ a b c : ℤ, n = a • E.q x + b • E.q y + c • E.q (x * y) := by
  have nn : ∀ {g : G}, (∀ n, g * E.i n ≠ 1) → E.q g ≠ 0 := by
    intro g hg
    apply E.q_ne tf
    have := hg 0
    rwa [E.i_zero, mul_one] at this
  have qx := nn H.nx
  have qy := nn H.ny
  have qz := nn H.nz
  have xz := (H.zz (E.s_q (x * y))).1
  have yz := (H.zz (E.s_q (x * y))).2
  have xy := H.yx (E.s_q y)
  have yx := H.xy (E.s_q x)
  obtain ⟨l1, _, f1, c1⟩ := E.cyclic tf hr (g := y) (h := x) qx qy qz (E.s_q x)
    (fun n hn => H.xy hn) xy xz (E.s_q y) yz
  obtain ⟨l2, _, f2, c2⟩ := E.cyclic tf hr (g := x) (h := y) qy qx qz (E.s_q y)
    (fun n hn => H.yx hn) yx yz (E.s_q x) xz
  obtain ⟨l3, _, f3, c3⟩ := E.cyclic tf hr (g := x) (h := x * y) qz qx qy (E.s_q _)
    (fun n hn => (H.zz hn).1) (by rw [E.s_mul, E.s_q, yx]) (by rw [E.s_mul, xy, map_neg, E.s_q])
    (E.s_q x) xy
  obtain ⟨⟨t1, o1⟩, e1⟩ := E.axis H.nx f1 c1 tf
  obtain ⟨⟨t2, o2⟩, e2⟩ := E.axis H.ny f2 c2 tf
  -- first normalise the squares of the two generators
  have H1 := H.adjust (-(t1 • l1)) (-(t2 • l2))
  have q1 : E.q (x * E.i (-(t1 • l1))) = l1 := by
    rw [E.q_mul_i, map_neg, map_zsmul, f1, o1]; module
  have q2 : E.q (y * E.i (-(t2 • l2))) = l2 := by
    rw [E.q_mul_i, map_neg, map_zsmul, f2, o2]; module
  have s1 := E.s_mul_i x (-(t1 • l1))
  have s2 := E.s_mul_i y (-(t2 • l2))
  generalize x * E.i (-(t1 • l1)) = x1 at *
  generalize y * E.i (-(t2 • l2)) = y1 at *
  have s3 : ∀ n, E.s (x1 * y1) n = E.s (x * y) n := by
    intro n; rw [E.s_mul, E.s_mul, s1, s2]
  obtain ⟨⟨t3, o3⟩, e3⟩ := E.axis H1.nz (l := l3) (by rw [s3, f3])
    (fun n hn => c3 n (by rw [← s3, hn])) tf
  -- then the square of the product
  have H2 := H1.adjust (t3 • l3) 0
  have g1 : E.s x1 l3 = -l3 := by rw [s1]; exact (H.zz f3).1
  have g2 : E.s y1 l3 = -l3 := by rw [s2]; exact (H.zz f3).2
  have g3 : E.s (x1 * y1) l3 = l3 := by rw [s3, f3]
  have q3 : E.q (x1 * E.i (t3 • l3)) = l1 := by
    rw [E.q_mul_i, map_zsmul, g1, q1]; module
  have q4 : E.q (x1 * E.i (t3 • l3) * (y1 * E.i 0)) = l3 := by
    have : x1 * E.i (t3 • l3) * (y1 * E.i 0) = x1 * y1 * E.i (-(t3 • l3)) := by
      rw [E.i_zero, mul_one, mul_assoc, E.hs, map_zsmul, g2, smul_neg, mul_assoc]
    rw [this, E.q_mul_i, map_neg, map_zsmul, g3, o3]; module
  refine ⟨_, _, H2, fun n => ?_⟩
  rw [q3, q4, E.i_zero, mul_one, q2]
  obtain ⟨a, ha⟩ := e1 n
  obtain ⟨b, hb⟩ := e2 n
  obtain ⟨c, hc⟩ := e3 n
  refine ⟨a, b, c, ?_⟩
  have hn := H.norm n
  rw [ha, hb, ← s3, hc] at hn
  rw [← sub_eq_zero]
  apply E.two_ne tf
  calc n - (a • l1 + b • l2 + c • l3) + (n - (a • l1 + b • l2 + c • l3))
      = n + n - (2 : ℤ) • (a • l1 + b • l2 + c • l3) := by module
    _ = 0 := by rw [hn]; module

end Ext
end KE
namespace KE
open OMA.S_mo_454329_c2

/-- sign attached to a parity -/
def sg (k : Bool) : ℤ := cond k (-1) 1

theorem sg_xor (k l : Bool) : sg (xor k l) = sg k * sg l := by cases k <;> cases l <;> rfl
theorem sg_sq (k : Bool) : sg k * sg k = 1 := by cases k <;> rfl

/-- signed translations of the lattice, a concrete group containing the Gardam group -/
structure Aff where
  k : Bool
  l : Bool
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

namespace Aff
instance : Mul Aff := ⟨fun g h => ⟨xor g.k h.k, xor g.l h.l, sg g.l * h.x + g.x, sg g.k * h.y + g.y,
  sg (xor g.k g.l) * h.z + g.z⟩⟩
instance : One Aff := ⟨⟨false, false, 0, 0, 0⟩⟩
instance : Inv Aff := ⟨fun g => ⟨g.k, g.l, -(sg g.l * g.x), -(sg g.k * g.y), -(sg (xor g.k g.l) * g.z)⟩⟩

theorem mul_def (g h : Aff) : g * h = ⟨xor g.k h.k, xor g.l h.l, sg g.l * h.x + g.x, sg g.k * h.y + g.y,
  sg (xor g.k g.l) * h.z + g.z⟩ := rfl
theorem one_def : (1 : Aff) = ⟨false, false, 0, 0, 0⟩ := rfl
theorem inv_def (g : Aff) :
  g⁻¹ = ⟨g.k, g.l, -(sg g.l * g.x), -(sg g.k * g.y), -(sg (xor g.k g.l) * g.z)⟩ := rfl

instance : Group Aff := Group.ofLeftAxioms
  (by
    rintro ⟨k, l, x, y, z⟩ ⟨k', l', x', y', z'⟩ ⟨k'', l'', x'', y'', z''⟩
    simp only [mul_def, sg_xor, Aff.mk.injEq, Bool.xor_assoc, true_and]
    refine ⟨?_, ?_, ?_⟩ <;> ring)
  (by
    rintro ⟨k, l, x, y, z⟩
    simp [mul_def, one_def, sg])
  (by
    rintro ⟨k, l, x, y, z⟩
    simp only [mul_def, one_def, inv_def, Aff.mk.injEq, Bool.xor_self, true_and]
    refine ⟨?_, ?_, ?_⟩ <;> ring)

theorem trans_pow (x y z : ℤ) (n : ℕ) :
    (⟨false, false, x, y, z⟩ : Aff) ^ n = ⟨false, false, n * x, n * y, n * z⟩ := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [pow_succ, ih, mul_def]
    simp only [sg, Bool.xor_self, cond_false, one_mul, Aff.mk.injEq, true_and]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem trans_zpow (x y z : ℤ) (n : ℤ) :
    (⟨false, false, x, y, z⟩ : Aff) ^ n = ⟨false, false, n * x, n * y, n * z⟩ := by
  cases n with
  | ofNat n => simp [trans_pow]
  | negSucc n =>
    rw [zpow_negSucc, trans_pow, inv_def]
    simp only [sg, Bool.xor_self, cond_false, one_mul, Aff.mk.injEq, true_and, Int.negSucc_eq]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> ring
end Aff

def ga : GardamGroup := PresentedGroup.of 0
def gb : GardamGroup := PresentedGroup.of 1

theorem rel1 : gb⁻¹ * ga ^ 2 * gb = (ga ^ 2)⁻¹ := by
  rw [← mul_inv_eq_one]
  exact PresentedGroup.one_of_mem (Or.inl rfl)

theorem rel2 : ga⁻¹ * gb ^ 2 * ga = (gb ^ 2)⁻¹ := by
  rw [← mul_inv_eq_one]
  exact PresentedGroup.one_of_mem (Or.inr rfl)

/-- universal property -/
theorem lift {H : Type*} [Group H] {c d : H} (h1 : d⁻¹ * c ^ 2 * d = (c ^ 2)⁻¹)
    (h2 : c⁻¹ * d ^ 2 * c = (d ^ 2)⁻¹) : ∃ f : GardamGroup →* H, f ga = c ∧ f gb = d := by
  have hf : ∀ r ∈ ({b⁻¹ * a ^ 2 * b * ((a ^ 2)⁻¹)⁻¹, a⁻¹ * b ^ 2 * a * ((b ^ 2)⁻¹)⁻¹} :
      Set (FreeGroup (Fin 2))), FreeGroup.lift ![c, d] r = 1 := by
    rintro r (rfl | rfl)
    · simp only [a, b, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_inv_eq_one]
      exact h1
    · simp only [a, b, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_inv_eq_one]
      exact h2
  refine ⟨PresentedGroup.toGroup hf, ?_, ?_⟩
  · exact PresentedGroup.toGroup.of hf
  · exact PresentedGroup.toGroup.of hf

theorem gen (g : GardamGroup) : g ∈ Subgroup.closure {ga, gb} := by
  have h := PresentedGroup.closure_range_of
    ({b⁻¹ * a ^ 2 * b * ((a ^ 2)⁻¹)⁻¹, a⁻¹ * b ^ 2 * a * ((b ^ 2)⁻¹)⁻¹} : Set (FreeGroup (Fin 2)))
  have h2 : g ∈ (⊤ : Subgroup GardamGroup) := Subgroup.mem_top g
  rw [← h] at h2
  refine Subgroup.closure_mono ?_ h2
  rintro _ ⟨j, rfl⟩
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gnf (g : GardamGroup) :
    ∃ w, (w = 1 ∨ w = ga ∨ w = gb ∨ w = ga * gb) ∧ ∃ p q r, g = w * T ga gb p q r :=
  nf rel1 rel2 g (gen g)

theorem map_T {H K : Type*} [Group H] [Group K] (f : H →* K) (c d : H) (p q r : ℤ) :
    f (T c d p q r) = T (f c) (f d) p q r := by simp [T]

def αa : Aff := ⟨true, false, 1, 1, 0⟩
def αb : Aff := ⟨false, true, 0, 1, 1⟩

theorem αT (p q r : ℤ) : T αa αb p q r = ⟨false, false, 2 * p, 2 * q, -2 * r⟩ := by
  have e1 : αa * αa = ⟨false, false, 2, 0, 0⟩ := by decide
  have e2 : αb * αb = ⟨false, false, 0, 2, 0⟩ := by decide
  have e3 : αa * αb * (αa * αb) = ⟨false, false, 0, 0, -2⟩ := by decide
  unfold T
  rw [e1, e2, e3, Aff.trans_zpow, Aff.trans_zpow, Aff.trans_zpow]
  simp only [Aff.mul_def, sg, Bool.xor_self, cond_false, Aff.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem exists_φ : ∃ f : GardamGroup →* Aff, f ga = αa ∧ f gb = αb :=
  lift (by decide) (by decide)

noncomputable def φ : GardamGroup →* Aff := exists_φ.choose
theorem φa : φ ga = αa := exists_φ.choose_spec.1
theorem φb : φ gb = αb := exists_φ.choose_spec.2
theorem φT (p q r : ℤ) : φ (T ga gb p q r) = ⟨false, false, 2 * p, 2 * q, -2 * r⟩ := by
  rw [map_T, φa, φb, αT]

theorem T_zero {H : Type*} [Group H] (c d : H) : T c d 0 0 0 = 1 := by simp [T]

theorem gtf : TorsionFree GardamGroup := by
  intro g hg n hn h
  have h1 : (φ g * φ g) ^ n = 1 := by
    rw [← map_mul, ← map_pow, ← pow_two, ← pow_mul, mul_comm, pow_mul, h, one_pow, map_one]
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  apply hg
  obtain ⟨w, hw, p, q, r, rfl⟩ := gnf g
  rcases hw with rfl | rfl | rfl | rfl
  · rw [one_mul, φT, Aff.mul_def] at h1
    simp only [sg, Bool.xor_self, cond_false, Aff.trans_pow, Aff.one_def, Aff.mk.injEq, true_and,
      mul_eq_zero, hn', false_or] at h1
    obtain ⟨rfl, rfl, rfl⟩ : p = 0 ∧ q = 0 ∧ r = 0 := by omega
    rw [one_mul, T_zero]
  · exfalso
    rw [map_mul, φT, φa, αa, Aff.mul_def, Aff.mul_def] at h1
    simp only [sg, Bool.xor_self, Bool.xor_false, Bool.false_xor, cond_false, cond_true, Aff.trans_pow,
      Aff.one_def, Aff.mk.injEq, true_and, mul_eq_zero, hn', false_or] at h1
    omega
  · exfalso
    rw [map_mul, φT, φb, αb, Aff.mul_def, Aff.mul_def] at h1
    simp only [sg, Bool.xor_self, Bool.xor_false, Bool.false_xor, cond_false, cond_true, Aff.trans_pow,
      Aff.one_def, Aff.mk.injEq, true_and, mul_eq_zero, hn', false_or] at h1
    omega
  · exfalso
    have e : αa * αb = ⟨true, true, 1, 0, -1⟩ := by decide
    rw [map_mul, φT, map_mul, φa, φb, e, Aff.mul_def, Aff.mul_def] at h1
    simp only [sg, Bool.xor_self, Bool.xor_false, Bool.false_xor, cond_false, cond_true, Aff.trans_pow,
      Aff.one_def, Aff.mk.injEq, true_and, mul_eq_zero, hn', false_or] at h1
    omega

theorem φ_inj : Function.Injective φ := by
  rw [injective_iff_map_eq_one]
  intro g h
  obtain ⟨w, hw, p, q, r, rfl⟩ := gnf g
  have e : αa * αb = ⟨true, true, 1, 0, -1⟩ := by decide
  rcases hw with rfl | rfl | rfl | rfl
  · rw [one_mul, φT] at h
    simp only [Aff.one_def, Aff.mk.injEq, true_and] at h
    obtain ⟨rfl, rfl, rfl⟩ : p = 0 ∧ q = 0 ∧ r = 0 := by omega
    rw [one_mul, T_zero]
  · rw [map_mul, φT, φa, αa, Aff.mul_def] at h
    simp [Aff.one_def] at h
  · rw [map_mul, φT, φb, αb, Aff.mul_def] at h
    simp [Aff.one_def] at h
  · rw [map_mul, φT, map_mul, φa, φb, e, Aff.mul_def] at h
    simp [Aff.one_def] at h

def Tz (v : Fin 3 → ℤ) : GardamGroup := T ga gb (v 0) (v 1) (v 2)

def Tm : Multiplicative (Fin 3 → ℤ) →* GardamGroup where
  toFun v := Tz v.toAdd
  map_one' := T_zero _ _
  map_mul' v w := (T_mul rel1 rel2 _ _ _ _ _ _).symm

theorem Tm_inj : Function.Injective Tm := by
  intro v w h
  have := congrArg φ h
  change φ (T ga gb _ _ _) = φ (T ga gb _ _ _) at this
  rw [φT, φT] at this
  simp only [Aff.mk.injEq, true_and] at this
  apply Multiplicative.toAdd.injective
  funext j
  fin_cases j
  · change v.toAdd 0 = w.toAdd 0; omega
  · change v.toAdd 1 = w.toAdd 1; omega
  · change v.toAdd 2 = w.toAdd 2; omega

theorem gext : IsExtension GardamGroup := by
  obtain ⟨π, πa, πb⟩ := lift (H := Multiplicative (ZMod 2 × ZMod 2))
    (c := Multiplicative.ofAdd (1, 0)) (d := Multiplicative.ofAdd (0, 1)) (by decide) (by decide)
  have πT : ∀ p q r, π (T ga gb p q r) = 1 := by
    intro p q r
    rw [map_T, πa, πb]
    have e1 : (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) * Multiplicative.ofAdd (1, 0) = 1 := by
      decide
    have e2 : (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) * Multiplicative.ofAdd (0, 1) = 1 := by
      decide
    have e3 : (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) * Multiplicative.ofAdd (0, 1) *
      (Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1)) = 1 := by decide
    unfold T
    rw [e1, e2, e3]; simp
  have hs : Function.Surjective π := by
    have : ∀ t : Multiplicative (ZMod 2 × ZMod 2), t = 1 ∨ t = Multiplicative.ofAdd (1, 0) ∨
      t = Multiplicative.ofAdd (0, 1) ∨ t = Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1) := by
      decide
    intro t
    rcases this t with h | h | h | h
    · exact ⟨1, by rw [map_one, h]⟩
    · exact ⟨ga, by rw [πa, h]⟩
    · exact ⟨gb, by rw [πb, h]⟩
    · exact ⟨ga * gb, by rw [map_mul, πa, πb, h]⟩
  have hr : Tm.range = π.ker := by
    ext g
    constructor
    · rintro ⟨v, rfl⟩; exact πT _ _ _
    · intro hg
      obtain ⟨w, hw, p, q, r, rfl⟩ := gnf g
      rw [MonoidHom.mem_ker, map_mul, πT, mul_one] at hg
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨Multiplicative.ofAdd ![p, q, r], (one_mul _).symm⟩
      · rw [πa] at hg; exact absurd hg (by decide)
      · rw [πb] at hg; exact absurd hg (by decide)
      · rw [map_mul, πa, πb] at hg; exact absurd hg (by decide)
  exact ⟨π.ker, inferInstance,
    ⟨((MonoidHom.ofInjective Tm_inj).trans (MulEquiv.subgroupCongr hr)).symm⟩,
    ⟨QuotientGroup.quotientKerEquivOfSurjective π hs⟩⟩

/-! ### the unit -/

/-- formal sum of a list of group elements over the field with two elements -/
noncomputable def fs {H : Type*} [Group H] (L : List H) : MonoidAlgebra (ZMod 2) H :=
  (L.map fun g => MonoidAlgebra.single g 1).sum

theorem fs_cons {H : Type*} [Group H] (g : H) (L : List H) :
    fs (g :: L) = MonoidAlgebra.single g 1 + fs L := by simp [fs]

theorem fs_append {H : Type*} [Group H] (L L' : List H) : fs (L ++ L') = fs L + fs L' := by simp [fs]

theorem fs_left {H : Type*} [Group H] (g : H) (L : List H) :
    MonoidAlgebra.single g 1 * fs L = fs (L.map (g * ·)) := by
  induction L with
  | nil => simp [fs]
  | cons h L ih => rw [fs_cons, mul_add, ih, List.map_cons, fs_cons, MonoidAlgebra.single_mul_single, one_mul]

def prodL {H : Type*} [Group H] (L L' : List H) : List H := L.flatMap fun g => L'.map (g * ·)

theorem fs_mul {H : Type*} [Group H] (L L' : List H) : fs L * fs L' = fs (prodL L L') := by
  induction L with
  | nil => simp [fs, prodL]
  | cons h L ih =>
    rw [fs_cons, add_mul, ih, fs_left]
    simp only [prodL, List.flatMap_cons, fs_append]

def tog {H : Type*} [DecidableEq H] (g : H) (L : List H) : List H :=
  if g ∈ L then L.erase g else g :: L

theorem fs_tog {H : Type*} [Group H] [DecidableEq H] (g : H) (L : List H) :
    fs (tog g L) = MonoidAlgebra.single g 1 + fs L := by
  unfold tog
  split_ifs with h
  · have : fs L = MonoidAlgebra.single g 1 + fs (L.erase g) := by
      rw [← fs_cons]
      exact ((List.perm_cons_erase h).map _).sum_eq
    rw [this, ← add_assoc, ← MonoidAlgebra.single_add, show (1 : ZMod 2) + 1 = 0 by decide]
    simp
  · exact fs_cons g L

theorem fs_red {H : Type*} [Group H] [DecidableEq H] (L : List H) : fs (L.foldr tog []) = fs L := by
  induction L with
  | nil => rfl
  | cons g L ih => rw [List.foldr_cons, fs_tog, ih, fs_cons]

theorem fs_coeff {H : Type*} [Group H] [DecidableEq H] (L : List H) (g : H) :
    (fs L).coeff g = (L.count g : ZMod 2) := by
  induction L with
  | nil => simp [fs]
  | cons h L ih =>
    rw [fs_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, List.count_cons]
    by_cases e : h = g <;> simp [e, add_comm]

/-- the element of a group coded by a normal form -/
def wd {H : Type*} [Group H] (c d : H) (t : Bool × Bool × ℤ × ℤ × ℤ) : H :=
  (cond t.1 c 1) * (cond t.2.1 d 1) * T c d t.2.2.1 (t.2.2).2.1 (t.2.2).2.2

def wα (t : Bool × Bool × ℤ × ℤ × ℤ) : Aff :=
  (cond t.1 αa 1) * (cond t.2.1 αb 1) * ⟨false, false, 2 * t.2.2.1, 2 * (t.2.2).2.1, -2 * (t.2.2).2.2⟩

theorem φwd (t : Bool × Bool × ℤ × ℤ × ℤ) : φ (wd ga gb t) = wα t := by
  obtain ⟨k, l, p, q, r⟩ := t
  unfold wd wα
  rw [map_mul, φT, map_mul]
  cases k <;> cases l <;> simp [φa, φb]

/-- the support of the unit found by Gardam, in normal form -/
def uL : List (Bool × Bool × ℤ × ℤ × ℤ) :=
   [(false, false, 0, 0, 0), (false, false, 0, 0, -1), (false, false, 0, 1, 0), (false, false, 0, 1, -1),
    (false, false, 1, 0, 0), (false, false, 1, 0, -1), (false, false, 1, 1, 0), (false, false, 1, 1, -1),
    (false, true, 0, -1, -1), (false, true, 0, 0, 0), (false, true, -1, 0, 0), (false, true, -1, 1, -1),
    (true, false, -1, 1, 0), (true, false, 0, 1, -1), (true, false, 0, 0, -1), (true, false, 1, 0, 0),
    (true, true, 1, 0, -1), (true, true, 0, 1, -1), (true, true, 0, 0, 0), (true, true, 0, -1, -1),
    (true, true, -1, 0, -1)]

/-- the support of its inverse -/
def vL : List (Bool × Bool × ℤ × ℤ × ℤ) :=
   [(false, false, -1, -1, 1), (false, false, -1, -1, 0), (false, false, -1, 0, 1), (false, false, -1, 0, 0),
    (false, false, 0, -1, 1), (false, false, 0, -1, 0), (false, false, 0, 0, 1), (false, false, 0, 0, 0),
    (false, true, 0, -2, -1), (false, true, 0, -1, 0), (false, true, -1, -1, 0), (false, true, -1, 0, -1),
    (true, false, -2, 1, 0), (true, false, -1, 1, -1), (true, false, -1, 0, -1), (true, false, 0, 0, 0),
    (true, true, 1, 0, 0), (true, true, 0, 1, 0), (true, true, 0, 0, -1), (true, true, 0, -1, 0),
    (true, true, -1, 0, 0)]

theorem uv : (prodL (uL.map wα) (vL.map wα)).foldr tog [] = [1] := by decide +kernel
theorem vu : (prodL (vL.map wα) (uL.map wα)).foldr tog [] = [1] := by decide +kernel

theorem fs_map (L : List (Bool × Bool × ℤ × ℤ × ℤ)) :
    MonoidAlgebra.mapDomainRingHom (ZMod 2) φ (fs (L.map (wd ga gb))) = fs (L.map wα) := by
  induction L with
  | nil => simp [fs]
  | cons t L ih =>
    rw [List.map_cons, List.map_cons, fs_cons, fs_cons, map_add, ih, ← φwd]
    simp

theorem map_inj : Function.Injective (MonoidAlgebra.mapDomainRingHom (ZMod 2) φ) :=
  MonoidAlgebra.mapDomain_injective φ_inj

theorem fs_one {H : Type*} [Group H] : fs [(1 : H)] = 1 := by simp [fs, MonoidAlgebra.one_def]

theorem gunit : ∃ u : (MonoidAlgebra (ZMod 2) GardamGroup)ˣ,
    ¬ IsTrivialUnit (u : MonoidAlgebra (ZMod 2) GardamGroup) := by
  refine ⟨⟨fs (uL.map (wd ga gb)), fs (vL.map (wd ga gb)), ?_, ?_⟩, ?_⟩
  · apply map_inj
    rw [map_mul, fs_map, fs_map, fs_mul, ← fs_red, uv, fs_one, map_one]
  · apply map_inj
    rw [map_mul, fs_map, fs_map, fs_mul, ← fs_red, vu, fs_one, map_one]
  · rintro ⟨g, c, _, h⟩
    change fs (uL.map (wd ga gb)) = _ at h
    have h2 := congrArg (MonoidAlgebra.mapDomainRingHom (ZMod 2) φ) h
    rw [fs_map] at h2
    have h3 : fs (uL.map wα) = MonoidAlgebra.single (φ g) c := by rw [h2]; simp
    have k1 := congrArg (fun x => x.coeff (1 : Aff)) h3
    have k2 := congrArg (fun x => x.coeff (wα (true, false, -1, 1, 0))) h3
    simp only [fs_coeff, MonoidAlgebra.coeff_single, Finsupp.single_apply] at k1 k2
    have c1 : (uL.map wα).count (1 : Aff) = 1 := by decide +kernel
    have c2 : (uL.map wα).count (wα (true, false, -1, 1, 0)) = 1 := by decide +kernel
    rw [c1] at k1
    rw [c2] at k2
    by_cases e : φ g = 1
    · rw [if_neg (by rw [e]; decide)] at k2
      simp at k2
    · rw [if_neg e] at k1
      simp at k1
end KE
namespace KE
open OMA.S_mo_454329_c2 Module

/-- the data extracted from an extension -/
theorem exists_ext {G : Type*} [Group G] (h : IsExtension G) :
    ∃ (E : Ext G (Fin 3 → ℤ)) (π : G →* Multiplicative (ZMod 2 × ZMod 2)),
      Function.Surjective π ∧ E.iHom.range = π.ker := by
  obtain ⟨N, hN, ⟨e⟩, ⟨e2⟩⟩ := h
  let π : G →* Multiplicative (ZMod 2 × ZMod 2) := e2.toMonoidHom.comp (QuotientGroup.mk' N)
  have hk : π.ker = N := by
    ext g
    rw [MonoidHom.mem_ker]
    change e2 (QuotientGroup.mk' N g) = 1 ↔ _
    rw [EmbeddingLike.map_eq_one_iff]
    exact QuotientGroup.eq_one_iff g
  have hs : Function.Surjective π := e2.surjective.comp (QuotientGroup.mk'_surjective N)
  have hsq : ∀ g : G, g * g ∈ N := by
    intro g
    rw [← hk, MonoidHom.mem_ker, map_mul]
    have : ∀ t : Multiplicative (ZMod 2 × ZMod 2), t * t = 1 := by decide
    exact this _
  have hc : ∀ (g : G) (n : N), g⁻¹ * n * g ∈ N := by
    intro g n
    simpa using hN.conj_mem n n.2 g⁻¹
  let E : Ext G (Fin 3 → ℤ) :=
    { i := fun v => (e.symm (Multiplicative.ofAdd v) : G)
      i_add := fun m n => by rw [ofAdd_add, map_mul]; rfl
      i_inj := fun m n h => Multiplicative.ofAdd.injective (e.symm.injective (Subtype.ext h))
      s := fun g => AddMonoidHom.mk' (fun v =>
        (e ⟨g⁻¹ * (e.symm (Multiplicative.ofAdd v) : G) * g, hc g _⟩).toAdd) (fun v w => by
          rw [← toAdd_mul, ← map_mul]
          congr 2
          apply Subtype.ext
          rw [ofAdd_add, map_mul]
          simp only [Subgroup.coe_mul]
          group)
      hs := fun g n => by simp [mul_assoc]
      q := fun g => (e ⟨g * g, hsq g⟩).toAdd
      hq := fun g => by simp }
  refine ⟨E, π, hs, ?_⟩
  rw [hk]
  ext g
  constructor
  · rintro ⟨v, rfl⟩
    exact (e.symm v).2
  · intro hg
    refine ⟨e ⟨g, hg⟩, ?_⟩
    change ((e.symm (e ⟨g, hg⟩) : N) : G) = g
    rw [e.symm_apply_apply]

/-- without invariant vectors the group is the Gardam group -/
theorem iso_of_adapted {G V : Type*} [Group G] [AddCommGroup V] (E : Ext G V) (tf : TF G)
    {x y : G} (H : E.Good x y)
    (hgen : ∀ n, ∃ a b c : ℤ, n = a • E.q x + b • E.q y + c • E.q (x * y)) :
    Nonempty (G ≃* GardamGroup) := by
  have h0 : ∀ {g : G}, (∀ n, g * E.i n ≠ 1) → g ≠ 1 := by
    intro g hg
    have := hg 0
    rwa [E.i_zero, mul_one] at this
  have r1 : y⁻¹ * x ^ 2 * y = (x ^ 2)⁻¹ := by
    rw [pow_two, E.hq, mul_assoc, E.hs, H.xy (E.s_q x), E.i_neg]; group
  have r2 : x⁻¹ * y ^ 2 * x = (y ^ 2)⁻¹ := by
    rw [pow_two, E.hq, mul_assoc, E.hs, H.yx (E.s_q y), E.i_neg]; group
  obtain ⟨f, fa, fb⟩ := lift r1 r2
  have fT : ∀ p q r, f (T ga gb p q r) = E.i (p • E.q x + q • E.q y + r • E.q (x * y)) := by
    intro p q r
    rw [map_T, fa, fb, E.i_add, E.i_add, E.i_zsmul, E.i_zsmul, E.i_zsmul, ← E.hq, ← E.hq, ← E.hq]
    rfl
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨w, hw, p, q, r, rfl⟩ := gnf g
    rw [map_mul, fT] at hg
    rcases hw with rfl | rfl | rfl | rfl
    · rw [map_one, one_mul, ← E.i_zero] at hg
      have hg := E.i_inj hg
      have yz := H.zz (E.s_q (x * y))
      obtain ⟨hq, hr, hp⟩ := E.indep tf (g := y) (h := x) (E.q_ne tf (h0 H.ny)) (E.q_ne tf (h0 H.nz))
        (E.q_ne tf (h0 H.nx)) (H.yx (E.s_q y)) yz.1 (E.s_q x) (E.s_q y) yz.2 q r p
        (by rw [← hg]; abel)
      rw [hq, hr, hp, one_mul, T_zero]
    · rw [fa] at hg; exact absurd hg (H.nx _)
    · rw [fb] at hg; exact absurd hg (H.ny _)
    · rw [map_mul, fa, fb] at hg; exact absurd hg (H.nz _)
  have surN : ∀ n, ∃ t, f t = E.i n := by
    intro n
    obtain ⟨p, q, r, h⟩ := hgen n
    exact ⟨_, by rw [h]; exact fT p q r⟩
  have sur : Function.Surjective f := by
    intro g
    obtain ⟨n, h | h | h | h⟩ := H.all g
    · obtain ⟨t, ht⟩ := surN n; exact ⟨t, by rw [ht, h]⟩
    · obtain ⟨t, ht⟩ := surN n; exact ⟨ga * t, by rw [map_mul, ht, fa, h]⟩
    · obtain ⟨t, ht⟩ := surN n; exact ⟨gb * t, by rw [map_mul, ht, fb, h]⟩
    · obtain ⟨t, ht⟩ := surN n; exact ⟨ga * gb * t, by rw [map_mul, map_mul, ht, fa, fb, h]⟩
  exact ⟨(MulEquiv.ofBijective f ⟨inj, sur⟩).symm⟩

theorem others {G : Type u} [Group G] (tf : TorsionFree G) (hG : IsExtension G)
    (hne : ¬ Nonempty (G ≃* GardamGroup)) : UniqueProds G := by
  obtain ⟨E, π, hs, hr⟩ := exists_ext hG
  have hfi : E.iHom.range.FiniteIndex := by rw [hr]; infer_instance
  have hrk : finrank ℤ (Fin 3 → ℤ) = 3 := by simp
  by_cases hinv : ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ ∀ g, E.s g v = v
  · obtain ⟨v, hv, h⟩ := hinv
    exact up_three E tf hrk hv h
  · exfalso
    apply hne
    obtain ⟨x, hx⟩ := hs (Multiplicative.ofAdd (1, 0))
    obtain ⟨y, hy⟩ := hs (Multiplicative.ofAdd (0, 1))
    have hi : ∀ n, π (E.i n) = 1 := by
      intro n
      have : E.i n ∈ E.iHom.range := ⟨Multiplicative.ofAdd n, rfl⟩
      rwa [hr] at this
    have hi' : ∀ g h, π g = π h → ∃ n, g = h * E.i n := by
      intro g h hgh
      have : h⁻¹ * g ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hgh, inv_mul_cancel]
      rw [← hr] at this
      obtain ⟨n, hn⟩ := this
      change E.i n.toAdd = _ at hn
      exact ⟨n.toAdd, by rw [hn]; group⟩
    have hall : ∀ g, ∃ n, g = E.i n ∨ g = x * E.i n ∨ g = y * E.i n ∨ g = x * y * E.i n := by
      have : ∀ t : Multiplicative (ZMod 2 × ZMod 2), t = 1 ∨ t = Multiplicative.ofAdd (1, 0) ∨
        t = Multiplicative.ofAdd (0, 1) ∨
        t = Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1) := by decide
      intro g
      rcases this (π g) with h | h | h | h
      · obtain ⟨n, hn⟩ := hi' g 1 (by rw [h, map_one])
        exact ⟨n, Or.inl (by rw [hn, one_mul])⟩
      · obtain ⟨n, hn⟩ := hi' g x (by rw [h, hx])
        exact ⟨n, Or.inr (Or.inl hn)⟩
      · obtain ⟨n, hn⟩ := hi' g y (by rw [h, hy])
        exact ⟨n, Or.inr (Or.inr (Or.inl hn))⟩
      · obtain ⟨n, hn⟩ := hi' g (x * y) (by rw [h, map_mul, hx, hy])
        exact ⟨n, Or.inr (Or.inr (Or.inr hn))⟩
    have H : E.Good x y := by
      refine ⟨fun n h => ?_, fun n h => ?_, fun n h => ?_, hall, fun n h1 h2 => ?_⟩
      · have := congrArg π h
        rw [map_mul, hi, hx, map_one] at this; exact absurd this (by decide)
      · have := congrArg π h
        rw [map_mul, hi, hy, map_one] at this; exact absurd this (by decide)
      · have := congrArg π h
        rw [map_mul, map_mul, hi, hx, hy, map_one] at this; exact absurd this (by decide)
      · by_contra hn
        apply hinv
        refine ⟨n, hn, fun g => ?_⟩
        obtain ⟨m, h | h | h | h⟩ := hall g
        · rw [h, E.s_i]
        · rw [h, E.s_mul_i, h1]
        · rw [h, E.s_mul_i, h2]
        · rw [h, E.s_mul_i, E.s_mul, h1, h2]
    obtain ⟨x', y', H', hgen⟩ := H.exists_adapted tf hrk.le
    exact iso_of_adapted E tf H' hgen
end KE

/-- Gardam's theorem, re-checked here and not claimed: `P` is torsion-free, an extension of the stated
type, and `F₂[P]` has a non-trivial unit. -/
theorem gardam_recheck : OMA.S_mo_454329_c2.TorsionFree OMA.S_mo_454329_c2.GardamGroup ∧
    OMA.S_mo_454329_c2.IsExtension OMA.S_mo_454329_c2.GardamGroup ∧
    ∃ u : (MonoidAlgebra (ZMod 2) OMA.S_mo_454329_c2.GardamGroup)ˣ,
      ¬ OMA.S_mo_454329_c2.IsTrivialUnit (u : MonoidAlgebra (ZMod 2) OMA.S_mo_454329_c2.GardamGroup) :=
  ⟨KE.gtf, KE.gext, KE.gunit⟩

theorem OMA.solution : type_of% @OMA.S_mo_454329_c2.main := by
  intro G _ tf hG hne F _ u
  have := KE.others tf hG hne
  exact KE.units_trivial u
