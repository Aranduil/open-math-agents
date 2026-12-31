import OMAReductions.R_mo_232975_R1
import Mathlib

-- Credit: @Aranduil
-- Source: https://mathoverflow.net/questions/232975
-- Source: M. Motiee, On normalizers of maximal subfields of division algebras,
-- Bull. Iranian Math. Soc. 43 (2017), 2051–2056, Corollary 2.3.
-- https://bims.iranjournals.ir/article_1082.html

/-!
A cyclic descent proof of the metabelian case of the subgroup criterion.

Choose a unit u acting nontrivially by conjugation on a commutative
subalgebra. Enlarge that subalgebra to one maximal among commutative
subalgebras stable under this conjugation. Write M for the result, C for
its centralizer and n for the order of the induced automorphism on M.

Any fixed element in C belongs to M by maximality. In particular u^n lies
in M, so conjugation has period n on C. For y,z in C and m in M, the sum
of the conjugates of m*z is fixed, hence commutes with y. Independence of
the distinct actions on m yields y*z = z*y. Thus C itself is commutative,
so maximality gives C = M.
-/

namespace MetabelianDescent

open Finset
open scoped commutatorElement

variable (F : Type) {D : Type} [Field F] [DivisionRing D] [Algebra F D]

/-- Inner automorphism associated to a unit. -/
def inner (u : Dˣ) : D ≃ₐ[F] D where
  toFun x := ↑u * x * ↑(u⁻¹)
  invFun x := ↑(u⁻¹) * x * ↑u
  left_inv x := by simp only [← mul_assoc, u.inv_mul, one_mul, Units.inv_mul_cancel_right]
  right_inv x := by simp only [← mul_assoc, u.mul_inv, one_mul, Units.mul_inv_cancel_right]
  map_mul' x y := by simp only [← mul_assoc, Units.inv_mul_cancel_right]
  map_add' x y := by rw [mul_add, add_mul]
  commutes' x := by rw [← Algebra.commutes x (↑u : D), Units.mul_inv_cancel_right]

theorem inner_pow_mul (u : Dˣ) (i : ℕ) (x : D) :
    (inner F u ^ i) x * (↑u : D) ^ i = (↑u : D) ^ i * x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', AlgEquiv.mul_apply, pow_succ', ← mul_assoc]
    change ↑u * (inner F u ^ i) x * ↑(u⁻¹) * ↑u * _ = _
    rw [Units.inv_mul_cancel_right, mul_assoc, ih, mul_assoc]

variable {F}

def Symmetric (s : Set D) : Prop := ∀ x ∈ s, ∀ y ∈ s, x * y = y * x

theorem adjoin_symmetric (F : Type) [Field F] [Algebra F D] {s : Set D}
    (hs : Symmetric s) : Symmetric (Algebra.adjoin F s : Set D) := by
  have hc := Algebra.isMulCommutative_adjoin F hs
  intro x hx y hy
  exact congrArg Subtype.val (hc.is_comm.comm (⟨x,hx⟩ : Algebra.adjoin F s) ⟨y,hy⟩)

def Stable (σ : D ≃ₐ[F] D) (A : Subalgebra F D) : Prop :=
  Symmetric (A : Set D) ∧ ∀ x ∈ A, σ x ∈ A

theorem stable_adjoin (σ : D ≃ₐ[F] D) (s : Set D) (hs : Symmetric s)
    (hin : ∀ x ∈ s, σ x ∈ Algebra.adjoin F s) : Stable σ (Algebra.adjoin F s) := by
  refine ⟨adjoin_symmetric F hs, ?_⟩
  have h : Algebra.adjoin F s ≤ (Algebra.adjoin F s).comap σ.toAlgHom :=
    Algebra.adjoin_le (fun {x} hx => hin x hx)
  exact fun _ hx => h hx

theorem initial (F : Type) [Field F] [Algebra F D] (H : Subgroup Dˣ)
    (hne : ∃ x y : H, x * y ≠ y * x) (hmet : derivedSeries H 2 = ⊥) :
    ∃ (u : Dˣ) (A : Subalgebra F D), Stable (inner F u) A ∧ ∃ x ∈ A, inner F u x ≠ x := by
  let B := derivedSeries H 1
  have hab (x : H) (hx : x ∈ B) (y : H) (hy : y ∈ B) : x * y = y * x := by
    have hc : ⁅x, y⁆ ∈ derivedSeries H 2 := Subgroup.commutator_mem_commutator hx hy
    rw [hmet] at hc
    exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hc)
  obtain ⟨u, z, hne', hz⟩ : ∃ u z : H, u * z ≠ z * u ∧ ∀ y ∈ B, z * y = y * z := by
    by_cases h : ∀ x : H, ∀ y ∈ B, x * y = y * x
    · obtain ⟨u,z,huz⟩ := hne
      exact ⟨u,z,huz,h z⟩
    · push Not at h
      obtain ⟨u,z,hz,huz⟩ := h
      exact ⟨u,z,huz,hab z hz⟩
  let f : H → D := fun x => (x.val : D)
  let T := insert z (B : Set H)
  let S := f '' T
  have hs : Symmetric S := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    apply congrArg f (show x * y = y * x from ?_)
    rcases Set.mem_insert_iff.mp hx with rfl | hxB <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyB
    · rfl
    · exact hz _ hyB
    · exact (hz _ hxB).symm
    · exact hab _ hxB _ hyB
  refine ⟨u.val, Algebra.adjoin F S, stable_adjoin _ _ hs ?_, f z,
    Algebra.subset_adjoin ⟨z, Set.mem_insert _ _, rfl⟩, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hc : ⁅u, x⁆ ∈ B :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have h : inner F u.val (f x) = f ⁅u, x⁆ * f x := by
      change f (u*x*u⁻¹) = f (⁅u, x⁆ * x)
      rw [commutatorElement_def, inv_mul_cancel_right]
    rw [h]
    exact (Algebra.adjoin F S).mul_mem
      (Algebra.subset_adjoin ⟨_,Set.mem_insert_of_mem _ hc,rfl⟩)
      (Algebra.subset_adjoin ⟨x,hx,rfl⟩)
  · intro h
    apply hne'
    apply Subtype.ext
    apply Units.val_injective
    change (↑u.val : D) * f z = f z * ↑u.val
    simpa only [pow_one, h] using (inner_pow_mul F u.val 1 (f z)).symm

variable [Module.Finite F D]

theorem field (A : Subalgebra F D) (hc : Symmetric (A : Set D)) : IsField A := by
  refine ⟨⟨0,1,zero_ne_one⟩, fun x y => Subtype.ext (hc _ x.prop _ y.prop), ?_⟩
  intro a ha
  have hi : Function.Injective (LinearMap.mulLeft F a) := fun _ _ h => mul_left_cancel₀ ha h
  exact LinearMap.surjective_of_injective hi 1

theorem maximal (σ : D ≃ₐ[F] D) (A : Subalgebra F D) (h : Stable σ A) :
    ∃ M : Subalgebra F D, A ≤ M ∧ Stable σ M ∧
      ∀ N : Subalgebra F D, M ≤ N → Stable σ N → N ≤ M := by
  have wf : WellFounded ((· > ·) : Subalgebra F D → _ → _) :=
    (IsNoetherian.wf (inferInstance : IsNoetherian F D)).onFun (f := Subalgebra.toSubmodule)
  obtain ⟨M,⟨ha,hs⟩,hm⟩ :=
    wf.has_min {M | A ≤ M ∧ Stable σ M} ⟨A, le_rfl, h⟩
  exact ⟨M,ha,hs, fun N hle hn => of_not_not fun hno =>
    hm N ⟨ha.trans hle, hn⟩ (lt_of_le_not_ge hle hno)⟩

theorem restriction (σ : D ≃ₐ[F] D) (M : Subalgebra F D) (hs : Stable σ M) :
    ∃ τ : M ≃ₐ[F] M, ∀ (i : ℕ) (x : M), (σ ^ i) x = ((τ ^ i) x : M) := by
  let f := (σ.toAlgHom.comp M.val).codRestrict M (fun x => hs.2 _ x.prop)
  have hi : Function.Injective f :=
    fun _ _ h => Subtype.ext (σ.injective (congrArg Subtype.val h))
  have hs' : Function.Surjective f :=
    LinearMap.surjective_of_injective (f := f.toLinearMap) hi
  let τ := AlgEquiv.ofBijective f ⟨hi,hs'⟩
  refine ⟨τ, ?_⟩
  intro i x
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', pow_succ' τ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]
    rfl

omit [Module.Finite F D] in
theorem fixed_mem (σ : D ≃ₐ[F] D) (M : Subalgebra F D) (hs : Stable σ M)
    (hmax : ∀ N : Subalgebra F D, M ≤ N → Stable σ N → N ≤ M)
    (x : D) (hx : x ∈ Subalgebra.centralizer F (M : Set D)) (hfix : σ x = x) : x ∈ M := by
  have hc := (Subalgebra.mem_centralizer_iff F).mp hx
  let S := insert x (M : Set D)
  have hS : Symmetric S := by
    intro y hy z hz
    rcases Set.mem_insert_iff.mp hy with rfl | hyM <;>
      rcases Set.mem_insert_iff.mp hz with rfl | hzM
    · rfl
    · exact (hc _ hzM).symm
    · exact hc _ hyM
    · exact hs.1 _ hyM _ hzM
  have hin : M ≤ Algebra.adjoin F S :=
    fun _ hy => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hy)
  refine hmax _ hin (stable_adjoin σ S hS ?_) (Algebra.subset_adjoin (Set.mem_insert _ _))
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | hyM
  · rw [hfix]
    exact Algebra.subset_adjoin (Set.mem_insert _ _)
  · exact hin (hs.2 _ hyM)

omit [Module.Finite F D] in
/-- Independence at the identity, with coefficients in a division ring. -/
theorem independent (M : Subalgebra F D) (hc : Symmetric (M : Set D))
    (σ : D ≃ₐ[F] D) (hs : ∀ i : ℕ, ∀ x ∈ M, (σ^i) x ∈ M)
    (s : Finset ℕ) (h0 : 0 ∈ s)
    (hd : ∀ i ∈ s, i ≠ 0 → ∃ t ∈ M, (σ^i) t ≠ t)
    (b : ℕ → D) (h : ∀ x ∈ M, ∑ i ∈ s, (σ^i) x * b i = 0) : b 0 = 0 := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases hn : ∃ i ∈ s, i ≠ 0
    · obtain ⟨i,hi,hi0⟩ := hn
      obtain ⟨t,ht,hne⟩ := hd _ hi hi0
      let c (j : ℕ) := ((σ^j) t - (σ^i) t) * b j
      have hsum (x : D) (hx : x ∈ M) : ∑ j ∈ s.erase i, (σ^j) x * c j = 0 := by
        rw [sum_erase_eq_sub hi]
        have hci : c i = 0 := by simp [c]
        rw [hci, mul_zero, sub_zero]
        calc
          _ = ∑ j ∈ s, ((σ^j) (x * t) * b j - (σ^i) t * ((σ^j) x * b j)) := by
            refine sum_congr rfl fun j _ => ?_
            dsimp [c]
            rw [← mul_assoc, mul_sub, map_mul, ← mul_assoc, hc _ (hs j _ hx) _ (hs i _ ht), sub_mul]
          _ = 0 := by
            rw [sum_sub_distrib, ← mul_sum, h _ (M.mul_mem hx ht), h x hx, mul_zero, sub_zero]
      have hzero := ih _ (erase_ssubset hi) (mem_erase.mpr ⟨hi0.symm,h0⟩)
        (fun j hj => hd j (mem_of_mem_erase hj)) c hsum
      simp only [c,pow_zero,AlgEquiv.one_apply] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne.symm)
    · have he : s = {0} := by
        ext i
        rw [mem_singleton]
        exact ⟨fun hi => by_contra fun hn' => hn ⟨i,hi,hn'⟩, fun h' => h'.symm ▸ h0⟩
      simpa only [he,sum_singleton,map_one,one_mul] using h 1 M.one_mem

omit [Module.Finite F D] in
theorem sum_fixed (σ : D ≃ₐ[F] D) (n : ℕ) (x : D) (hx : (σ^n) x = x) :
    σ (∑ i ∈ range n, (σ^i) x) = ∑ i ∈ range n, (σ^i) x := by
  have h := (sum_range_succ' (fun i => (σ^i) x) n).symm.trans
    (sum_range_succ (fun i => (σ^i) x) n)
  simp only [hx,pow_zero,AlgEquiv.one_apply,pow_succ',AlgEquiv.mul_apply] at h
  rw [map_sum]
  exact add_right_cancel h

omit [Module.Finite F D] in
theorem stable_centralizer (σ : D ≃ₐ[F] D) (M : Subalgebra F D)
    (τ : M ≃ₐ[F] M) (hτ : ∀ (i : ℕ) (x : M), (σ ^ i) x = ((τ ^ i) x : M))
    (i : ℕ) (x : D) (hx : x ∈ Subalgebra.centralizer F (M : Set D)) :
    (σ^i) x ∈ Subalgebra.centralizer F (M : Set D) := by
  apply (Subalgebra.mem_centralizer_iff F).mpr
  intro y hy
  obtain ⟨z,hz⟩ := (τ^i).surjective ⟨y,hy⟩
  have he : (σ^i) (z : D) = y := (hτ i z).trans (congrArg Subtype.val hz)
  rw [← he, ← map_mul, ← map_mul, (Subalgebra.mem_centralizer_iff F).mp hx _ z.prop]

omit [Module.Finite F D] in
theorem period (u : Dˣ) (M : Subalgebra F D) (hs : Stable (inner F u) M)
    (hmax : ∀ N : Subalgebra F D, M ≤ N → Stable (inner F u) N → N ≤ M)
    (n : ℕ) (hn : ∀ x ∈ M, (inner F u ^ n) x = x) (y : D)
    (hy : y ∈ Subalgebra.centralizer F (M : Set D)) : (inner F u ^ n) y = y := by
  have hc : (↑u : D)^n ∈ Subalgebra.centralizer F (M : Set D) := by
    refine (Subalgebra.mem_centralizer_iff F).mpr fun x hx => ?_
    simpa only [hn x hx] using inner_pow_mul F u n x
  have hf : inner F u ((↑u : D)^n) = (↑u : D)^n := by
    rw [map_pow]
    have h : inner F u (↑u : D) = (↑u : D) := Units.mul_inv_cancel_right _ _
    rw [h]
  have hw := fixed_mem _ _ hs hmax _ hc hf
  exact mul_right_cancel₀ (pow_ne_zero n u.ne_zero)
    ((inner_pow_mul F u n y).trans ((Subalgebra.mem_centralizer_iff F).mp hy _ hw))

theorem centralizer_le (u : Dˣ) (M : Subalgebra F D) (hs : Stable (inner F u) M)
    (hmax : ∀ N : Subalgebra F D, M ≤ N → Stable (inner F u) N → N ≤ M) :
    Subalgebra.centralizer F (M : Set D) ≤ M := by
  let σ := inner F u
  let C := Subalgebra.centralizer F (M : Set D)
  let : Field M := (field M hs.1).toField
  obtain ⟨τ,hτ⟩ := restriction σ M hs
  let n := orderOf τ
  have hn : 0 < n := orderOf_pos τ
  have hnM (x : D) (hx : x ∈ M) : (σ^n) x = x := by
    simpa only [n,pow_orderOf_eq_one,AlgEquiv.one_apply] using hτ n ⟨x,hx⟩
  have hd : ∀ i ∈ range n, i ≠ 0 → ∃ t ∈ M, (σ^i) t ≠ t := by
    intro i hi hne
    by_contra! h
    apply pow_ne_one_of_lt_orderOf (x := τ) hne (mem_range.mp hi)
    ext x
    exact (hτ i x).symm.trans (h _ x.prop)
  have hm (i : ℕ) (x : D) (hx : x ∈ M) : (σ^i) x ∈ M :=
    (hτ i ⟨x,hx⟩).symm ▸ ((τ^i) ⟨x,hx⟩).prop
  have hC : ∀ i : ℕ, ∀ x ∈ C, (σ^i) x ∈ C := stable_centralizer σ M τ hτ
  have hle : M ≤ C := fun x hx => (Subalgebra.mem_centralizer_iff F).mpr fun _ ht =>
    hs.1 _ ht x hx
  have hfixed (x : D) (hx : x ∈ C) : ∑ i ∈ range n, (σ^i) x ∈ M :=
    fixed_mem σ M hs hmax _ (C.sum_mem (fun i _ => hC i x hx))
      (sum_fixed σ n x (period u M hs hmax n hnM x hx))
  refine hmax C hle ⟨?_, fun x hx => by simpa only [pow_one] using hC 1 x hx⟩
  intro y hy z hz
  let b (i : ℕ) := y * (σ^i) z - (σ^i) z * y
  have hb (m : D) (h : m ∈ M) : ∑ i ∈ range n, (σ^i) m * b i = 0 := by
    have hc := (Subalgebra.mem_centralizer_iff F).mp hy
    calc
      _ = ∑ i ∈ range n, (y * (σ^i) (m*z) - (σ^i) (m*z) * y) := by
        refine sum_congr rfl fun i _ => ?_
        dsimp [b]
        rw [mul_sub,map_mul,← mul_assoc, hc _ (hm i _ h), mul_assoc, mul_assoc _ _ y]
      _ = 0 := by
        rw [sum_sub_distrib, ← mul_sum, ← sum_mul,
          hc _ (hfixed _ (C.mul_mem (hle h) hz)), sub_self]
  have h := independent M hs.1 σ hm _ (mem_range.mpr hn) hd b hb
  simpa only [b,pow_zero,AlgEquiv.one_apply,sub_eq_zero] using h

theorem maximal_field (F : Type) [Field F] [Algebra F D] [Module.Finite F D] (H : Subgroup Dˣ)
    (hne : ∃ x y : H, x * y ≠ y * x) (hmet : derivedSeries H 2 = ⊥) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (ι : K →ₐ[F] D),
      Set.range ι = {x : D | ∀ k : K, x * ι k = ι k * x} ∧
        ∃ σ : K ≃ₐ[F] K, ∃ k : K, σ k ≠ k := by
  obtain ⟨u,A,hA,x,hx,hmove⟩ := initial F H hne hmet
  obtain ⟨M,hle,hs,hmax⟩ := maximal _ _ hA
  let : Field M := (field M hs.1).toField
  obtain ⟨τ,hτ⟩ := restriction _ _ hs
  refine ⟨M,inferInstance,inferInstance,M.val,?_,τ,⟨x,hle hx⟩,?_⟩
  · ext y
    constructor
    · rintro ⟨z,rfl⟩ t
      exact hs.1 _ z.prop _ t.prop
    · intro hy
      have hc : y ∈ Subalgebra.centralizer F (M : Set D) :=
        (Subalgebra.mem_centralizer_iff F).mpr fun z hz => (hy ⟨z,hz⟩).symm
      exact ⟨⟨y,centralizer_le u M hs hmax hc⟩,rfl⟩
  · intro h
    apply hmove
    simpa only [pow_one,h] using hτ 1 ⟨x,hle hx⟩

end MetabelianDescent

theorem OMA.solution : OMA.R_mo_232975_R1.H2 := by
  intro F D _ _ _ _ _ H hne hmet
  exact MetabelianDescent.maximal_field F H hne hmet
