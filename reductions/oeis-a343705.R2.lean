import OMAStatements.S_oeis_a343705
import Mathlib

/-!
# Recurrent differences among exceptions to four positive cubes

Source: https://oeis.org/A343705. Compare #251753, which assumes that
four positive cubes suffice beyond a threshold. Here an infinite set
of exceptions is allowed. We use the classical tangent construction for
sums of two cubes, retaining positive differences and odd scaling factors.
-/

namespace OMA.R_oeis_a343705_R2

open OMA.S_oeis_a343705 Finset

private def miss (n : ℕ) : Prop :=
  ¬ ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a^3 + b^3 + c^3 + d^3 = n

/-- Arbitrarily large families of positive differences of cubes of the
form 7 times the cube of a common odd multiplier. -/
def H1 : Prop := ∀ m : ℕ, ∃ k : ℕ, 0 < k ∧ Odd k ∧ ∃ S : Finset ℕ, S.card = m ∧
  ∀ a ∈ S, ∃ b : ℕ, 0 < b ∧ a^3 = b^3 + 7*k^3

/-- Only the local multiplicity of a prescribed difference is bounded.
For each k and window length W it suffices to find one dilation by a
positive cube. The location threshold can depend on this choice. -/
def H2 : Prop := ∃ C : ℕ, ∀ k : ℕ, 0 < k → Odd k → ∀ W : ℕ,
  ∃ q B : ℕ, 0 < q ∧ ∀ x ≥ B, ∀ T : Finset ℕ,
    (∀ t ∈ T, x ≤ t ∧ t+7*(k*q)^3 ≤ x+W*q^3 ∧ miss t ∧ miss (t+7*(k*q)^3)) →
      T.card ≤ C

section Differences

private lemma not_twice (a b : ℤ) (hb : 0 < b) : a^3 ≠ 2*b^3 := by
  intro he
  have e : a.natAbs^3 = 2*b.natAbs^3 := by
    simpa only [Int.natAbs_mul,Int.natAbs_pow,show Int.natAbs 2 = 2 by decide] using congrArg Int.natAbs he
  have nz : b.natAbs ≠ 0 := by omega
  have h := congrArg (fun n : ℕ => n.factorization 2) e
  simp only [Nat.factorization_mul (by decide : 2 ≠ 0) (pow_ne_zero 3 nz),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization_self] at h
  omega

private lemma diff_to_sum (a b : ℤ) :
    (a*(a^3-2*b^3))^3 + (b*(2*a^3-b^3))^3 =
      (a^3-b^3)*(a^3+b^3)^3 := by ring

private lemma sum_to_diff (a b : ℤ) :
    (a*(a^3+2*b^3))^3 - (b*(2*a^3+b^3))^3 =
      (a^3+b^3)*(a^3-b^3)^3 := by ring

/-- One or two tangent steps give a new positive difference. The scaling
is odd, but the product of the new bases gains a factor of two. -/
private lemma advance (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < a^3-b^3) (ho : Odd (a^3-b^3)) :
    ∃ u v k : ℤ, 0 < u ∧ 0 < v ∧ 0 < k ∧ Odd k ∧
      u^3-v^3 = (a^3-b^3)*k^3 ∧ 2*(a*b) ∣ u*v := by
  let x := a*(a^3-2*b^3)
  let y := b*(2*a^3-b^3)
  let t := a^3+b^3
  have ht : 0 < t := by unfold t; positivity
  have hot : Odd t := by
    rw [Int.odd_iff] at ho ⊢
    unfold t
    omega
  have hy : 0 < y := mul_pos hb (by linarith [show 0 < a^3 by positivity])
  have hx : x ≠ 0 := mul_ne_zero ha.ne' (sub_ne_zero.mpr (not_twice a b hb))
  have eq : x^3 + y^3 = (a^3-b^3)*t^3 := diff_to_sum a b
  have hxy : 2*(a*b) ∣ x*y := by
    have he : 2 ∣ (a^3-2*b^3)*(2*a^3-b^3) := by
      rw [Int.odd_iff] at ho
      by_cases h : 2 ∣ (a^3-2*b^3)
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right (by omega) _
    obtain ⟨r,hr⟩ := he
    refine ⟨r,?_⟩
    unfold x y
    linear_combination a*b*hr
  rcases lt_or_gt_of_ne hx with hx | hx
  · refine ⟨y,-x,t,hy,by omega,ht,hot,by linarith,?_⟩
    rw [mul_neg,mul_comm y x]
    exact dvd_neg.mpr hxy
  have hg : Odd (x^3+y^3) := eq.symm ▸ ho.mul hot.pow
  let u := x*(x^3+2*y^3)
  let v := y*(2*x^3+y^3)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have he : u^3-v^3 = (a^3-b^3)*(t*(x^3-y^3))^3 := by
    unfold u v
    rw [sum_to_diff,eq,mul_pow t (x^3-y^3),mul_assoc]
  have dv : 2*(a*b) ∣ u*v := by
    refine hxy.trans ⟨(x^3+2*y^3)*(2*x^3+y^3),?_⟩
    unfold u v
    ring
  have hdiff : Odd (x^3-y^3) := by
    rw [Int.odd_iff] at hg ⊢
    omega
  have hne : x^3 ≠ y^3 := by rw [Int.odd_iff] at hg;omega
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨v,u,t * (-(x^3-y^3)),hv,hu,mul_pos ht (by omega),
      hot.mul hdiff.neg,?_,by rw [mul_comm v u];exact dv⟩
    linear_combination -he
  · exact ⟨u,v,t*(x^3-y^3),hu,hv,mul_pos ht (by omega),hot.mul hdiff,he,dv⟩

private lemma stepNat {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (ho : Odd d) (he : a^3 = b^3+d) :
    ∃ u v k : ℕ, 0 < u ∧ 0 < v ∧ 0 < k ∧ Odd k ∧
      u^3 = v^3 + d*k^3 ∧ 2*(a*b) ∣ u*v := by
  have e : (a : ℤ)^3 - (b : ℤ)^3 = d := by
    have h : (a : ℤ)^3 = (b : ℤ)^3 + d := by exact_mod_cast he
    omega
  obtain ⟨u,v,k,hu,hv,hk,hko,eq,dv⟩ :=
    advance a b (by omega) (by omega) (by omega) (by rw [e]; exact ho.natCast)
  rw [e] at eq
  refine ⟨u.toNat,v.toNat,k.toNat,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [← Int.odd_coe_nat,Int.toNat_of_nonneg hk.le]
    exact hko
  · apply Int.natCast_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg hu.le,Int.toNat_of_nonneg hv.le,Int.toNat_of_nonneg hk.le]
    omega
  · rw [← Int.natCast_dvd_natCast]
    push_cast
    rw [Int.toNat_of_nonneg hu.le,Int.toNat_of_nonneg hv.le]
    exact dv

/-- Run the construction recursively from the new pair first. All products
in that family contain twice the old product as a factor. Scaling the
old pair by the common odd multiplier keeps it out of the family. -/
private lemma many (m : ℕ) {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (ho : Odd d) (he : a^3 = b^3+d) :
    ∃ k : ℕ, 0 < k ∧ Odd k ∧ ∃ S : Finset ℕ, S.card = m ∧
      ∀ x ∈ S, ∃ y : ℕ, 0 < y ∧ x^3 = y^3+d*k^3 ∧ a*b ∣ x*y := by
  induction m generalizing a b d with
  | zero => exact ⟨1,by decide,by decide,∅,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨u,v,k,hu,hv,hk,hko,eq,dv⟩ := stepNat ha hb hd ho he
    obtain ⟨l,hl,hlo,S,hs,rep⟩ := ih hu hv (by positivity : 0 < d*k^3) (ho.mul hko.pow) eq
    let t := k*l
    have ht : 0 < t := mul_pos hk hl
    have hot : Odd t := hko.mul hlo
    have et : (a*t)^3 = (b*t)^3 + d*t^3 := by rw [mul_pow a t,mul_pow b t,he,add_mul]
    have fresh : a*t ∉ S := by
      intro hin
      obtain ⟨y,_,ey,dy⟩ := rep (a*t) hin
      rw [mul_assoc,← mul_pow] at ey
      change (a*t)^3 = y^3 + d*t^3 at ey
      have hy : y = b*t := Nat.pow_left_injective (by decide : 3 ≠ 0)
        (show y^3 = (b*t)^3 by omega)
      have H := dv.trans dy
      rw [hy,show a*t*(b*t) = a*b*(t*t) by ring,mul_comm 2 (a*b),
        mul_dvd_mul_iff_left (by positivity : a*b ≠ 0)] at H
      have odd := Nat.odd_iff.mp (hot.mul hot)
      omega
    refine ⟨t,ht,hot,insert (a*t) S,by rw [card_insert_of_notMem fresh,hs],?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨b*t,mul_pos hb ht,et,⟨t*t,by ring⟩⟩
    · obtain ⟨y,hy,ey,dy⟩ := rep x hx
      exact ⟨y,hy,by rw [mul_assoc,← mul_pow] at ey;exact ey,
        (dvd_mul_left (a*b) 2).trans (dv.trans dy)⟩

end Differences

theorem H1_holds : H1 := by
  intro m
  obtain ⟨k,hk,ho,S,hs,h⟩ := many m (by decide : 0 < 2) (by decide : 0 < 1)
    (by decide : 0 < 7) (by decide) (by decide)
  refine ⟨k,hk,ho,S,hs,?_⟩
  intro a ha
  obtain ⟨b,hb,e,_⟩ := h a ha
  exact ⟨b,hb,e⟩

private lemma finite_reps (n : ℕ) : (representations n).Finite := by
  classical
  let pool : Multiset ℕ := 5 • (range (n+1)).val
  refine pool.powerset.toFinset.finite_toSet.subset ?_
  intro s hs
  obtain ⟨hc,hp,he⟩ := hs
  change s ∈ pool.powerset.toFinset
  rw [Multiset.mem_toFinset,Multiset.mem_powerset,Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ s
  · have h3 : x^3 ≤ n := he ▸ Multiset.le_sum_of_mem (m := s.map (· ^ 3))
      (Multiset.mem_map.mpr ⟨x,hx,rfl⟩)
    have hle : x ≤ x^3 := by
      have h := hp x hx
      have hx2 : 0 < x^2 := by positivity
      nlinarith [Nat.mul_le_mul_left x hx2]
    have hm : x ∈ (range (n+1)).val := by rw [Finset.mem_val,mem_range];omega
    have hb := Multiset.count_pos.mpr hm
    have hu := Multiset.count_le_card x s
    unfold pool
    rw [Multiset.count_nsmul]
    omega
  · have h := mt Multiset.count_pos.mp hx
    omega

/-- At most five bases per representation can spoil a translated
four-cube exception. This is the support count used in #251753. -/
private lemma blockers {n r : ℕ} (hn : (representations n).ncard ≤ r) :
    ∃ U : Finset ℕ, U.card ≤ 5*r ∧
      ∀ x : ℕ, 0 < x → x^3 ≤ n → x ∉ U → miss (n-x^3) := by
  classical
  have fin := finite_reps n
  let U := fin.toFinset.biUnion Multiset.toFinset
  have sz : fin.toFinset.card ≤ r := (Set.ncard_eq_toFinset_card _ fin).symm.le.trans hn
  refine ⟨U,?_,?_⟩
  · rw [mul_comm]
    refine le_trans ?_ (Nat.mul_le_mul_right 5 sz)
    apply card_biUnion_le_card_mul
    intro s hs
    exact (Multiset.toFinset_card_le s).trans (fin.mem_toFinset.mp hs).1.le
  intro x hx hxn hxu
  rintro ⟨a,b,c,d,ha,hb,hc,hd,eq⟩
  let s : Multiset ℕ := ↑([x,a,b,c,d] : List ℕ)
  have h : s ∈ representations n := by
    refine ⟨by simp [s],?_,?_⟩
    · intro t ht
      simp [s] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> assumption
    · have he : x^3 + a^3 + b^3 + c^3 + d^3 = n := by omega
      simpa [s,add_assoc] using he
  exact hxu (mem_biUnion.mpr ⟨s,fin.mem_toFinset.mpr h,by simp [s]⟩)

/-- A large n in a fixed fibre produces a cluster of exceptions separated
by one and the same difference. All pairs fit inside the original span. -/
private lemma cluster {n r k : ℕ} {S : Finset ℕ}
    (hn : (representations n).ncard ≤ r)
    (hw : ∀ a ∈ S, ∃ b : ℕ, 0 < b ∧ a^3 = b^3+7*k^3)
    (hbig : S.sup (fun a => a^3) ≤ n) :
    ∃ T : Finset ℕ, S.card ≤ T.card + 10*r ∧
      ∀ t ∈ T, n-S.sup (fun a => a^3) ≤ t ∧ t+7*k^3 ≤ n ∧ miss t ∧ miss (t+7*k^3) := by
  obtain ⟨U,hU,hmiss⟩ := blockers hn
  let A := S.image (fun a => a^3)
  let D := U.image (fun x => x^3) ∪ U.image (fun x => x^3+7*k^3)
  have hD : D.card ≤ 10*r :=
    (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))
  have ha : A.card = S.card := card_image_of_injective _ (Nat.pow_left_injective (by decide))
  have bound : ∀ z ∈ A, z ≤ S.sup (fun a => a^3) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact Finset.le_sup (f := fun u : ℕ => u^3) ha
  let f := fun z : ℕ => n-z
  refine ⟨(A \ D).image f,?_,?_⟩
  · have inj : Set.InjOn f ↑(A \ D) := by
      intro z hz v hv he
      have bz := bound z (mem_sdiff.mp hz).1
      have bv := bound v (mem_sdiff.mp hv).1
      unfold f at he
      omega
    rw [card_image_of_injOn inj]
    have ht : (A ∩ D).card ≤ D.card := card_le_card inter_subset_right
    have := card_sdiff_add_card_inter A D
    omega
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  obtain ⟨hz,hnot⟩ := mem_sdiff.mp hz
  have bz := bound z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨b,hb,he⟩ := hw a ha
  have hnA : a ∉ U := fun h => hnot (mem_union_left _ (mem_image_of_mem _ h))
  have hnB : b ∉ U := by
    intro h
    apply hnot
    rw [he]
    exact mem_union_right _ (mem_image_of_mem _ h)
  have hbp : 0 < b^3 := by positivity
  have hap : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega] at he
    norm_num at he
    omega
  unfold f
  refine ⟨by omega,by omega,hmiss a hap (by omega) hnA,?_⟩
  rw [show n-a^3+7*k^3 = n-b^3 by omega]
  exact hmiss b hb (by omega) hnB

/-- The same local condition forces the five-cube count to tend to infinity. -/
theorem sparse_fibres (h1 : H1) (h2 : H2) (r : ℕ) :
    {n : ℕ | (representations n).ncard ≤ r}.Finite := by
  obtain ⟨C,hC⟩ := h2
  obtain ⟨k,hk,ho,S,hs,hw⟩ := h1 (C+10*r+1)
  let W := S.sup (fun a => a^3)
  obtain ⟨q,B,hq,hB⟩ := hC k hk ho W
  let A := S.image (fun a => a*q)
  have sz : A.card = S.card := card_image_of_injective _ (fun a b e =>
    Nat.eq_of_mul_eq_mul_right hq e)
  have span : A.sup (fun a => a^3) ≤ W*q^3 := by
    apply Finset.sup_le
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Finset.le_sup (f := fun a : ℕ => a^3) ha)
  have pairs : ∀ a ∈ A, ∃ b : ℕ, 0 < b ∧ a^3 = b^3+7*(k*q)^3 := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,he⟩ := hw a ha
    exact ⟨b*q,mul_pos hb hq,by rw [mul_pow a q,mul_pow b q,mul_pow k q,he];ring⟩
  refine (Set.finite_lt_nat (B+W*q^3)).subset ?_
  intro n hn
  change n < B+W*q^3
  by_contra! hlarge
  obtain ⟨T,ht,h⟩ := cluster hn pairs (span.trans (by omega))
  have le := hB (n-W*q^3) (by omega) T (by
    intro t hT
    obtain ⟨lo,hi,ht,hu⟩ := h t hT
    exact ⟨by omega,by omega,ht,hu⟩)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343705.main :=
  fun h1 h2 => (sparse_fibres h1 h2 3).subset (fun _ h => le_of_eq h)

end OMA.R_oeis_a343705_R2
