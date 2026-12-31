import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Disconnected matchings with a stable pair (ties with rank `< 3`, `A.card = 3`)

Original degree-seven problem by @thatoneguy006.

Kernel proof of the unique cross-collision (`k = 3`) sub-case with ties with rank `< 3`, `A.card = 3`.
Restricts the compatibility graphs, scenes, orbit certificates, and
difference-walk batches strictly to the configurations matching this branch.
-/

/- Arguments on the two projections. -/
namespace J
open Finset Function Module
open scoped Classical
set_option maxHeartbeats 1200000 in
theorem no_trade (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (ci : Injective c)
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (t : Fin 6 → ℚ) (total : ∑ h,t h = 0)
    (cancel : ∀ f : ℚ → ℚ, ∑ h, t h * ∑ i, f (u h i) = 0) : ∀ h, t h = 0 := by
  let C := univ.image c
  let V := C ∪ univ.image (fun p : Fin 6 × Fin 7 => u p.1 p.2)
  let I := fun h z => univ.filter fun i => u h i = z
  let occ := fun h z => ((I h z).card : ℚ)
  let required := fun (h : Fin 6) (z : ℚ) => if z ∈ C.erase (c h) then (1:ℚ) else 0
  let spill := fun h z => occ h z - required h z
  have have_cell (h z) (hz : z ∈ C.erase (c h)) : (I h z).Nonempty := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    obtain ⟨i,hi⟩ := (cover h j).mpr (fun e => ne (congrArg c e))
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have nonneg (h z) : 0 ≤ spill h z := by
    dsimp only [spill,occ,required]
    by_cases hz : z ∈ C.erase (c h)
    · rw [if_pos hz,sub_nonneg]
      exact_mod_cast card_pos.mpr (have_cell h z hz)
    · rw [if_neg hz,sub_zero]
      positivity
  have active (h z) (nz : spill h z ≠ 0) :
      (∃ i, u h i = z) ∧ ((∀ j, c j ≠ z) ∨ ∃ a b, a ≠ b ∧ u h a = z ∧ u h b = z) := by
    have pos := lt_of_le_of_ne (nonneg h z) (Ne.symm nz)
    change 0 < ((I h z).card : ℚ) - (if z ∈ C.erase (c h) then 1 else 0) at pos
    have hit : 0 < (I h z).card := by
      have hh : 0 < ((I h z).card : ℚ) := by split at pos <;> linarith only [pos]
      exact_mod_cast hh
    obtain ⟨i,hi⟩ := card_pos.mp hit
    have e := (mem_filter.mp hi).2
    refine ⟨⟨i,e⟩,?_⟩
    by_cases hz : z ∈ C
    · right
      have ne : z ≠ c h := fun he => (cover h h).mp ⟨i,e.trans he⟩ rfl
      rw [if_pos (mem_erase.mpr ⟨ne,hz⟩), sub_pos] at pos
      obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (I h z).card by exact_mod_cast pos)
      exact ⟨a,b,ab,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
    · exact Or.inl fun j eq => hz (mem_image.mpr ⟨j,mem_univ _,eq⟩)
  have separate (z : ℚ) :
      (∑ h, |t h| * spill h z) = |∑ h, t h * spill h z| := by
    by_cases live : ∃ h, spill h z ≠ 0
    · obtain ⟨h,hh⟩ := live
      obtain ⟨⟨i,e⟩,eh⟩ := active h z hh
      have unique (k) (ne : k ≠ h) : spill k z = 0 := by
        by_contra hk
        obtain ⟨hit,ek⟩ := active k z hk
        subst z
        exact apart h k ne.symm i eh hit ek
      rw [sum_eq_single h (fun k _ ne => by rw [unique k ne,mul_zero]) (by simp),
          sum_eq_single h (fun k _ ne => by rw [unique k ne,mul_zero]) (by simp),
          abs_mul,abs_of_nonneg (nonneg _ _)]
    · push Not at live
      simp [live]
  have occ_sum (h z) : occ h z = ∑ i, if u h i = z then (1:ℚ) else 0 := by
    rw [sum_boole]
  have mass (h) : ∑ z ∈ V, spill h z = 2 := by
    dsimp only [spill,required]
    simp_rw [occ_sum]
    rw [sum_sub_distrib,sum_comm]
    have val (i) : ∑ z ∈ V, (if u h i = z then (1:ℚ) else 0) = 1 := by
      have m : u h i ∈ V := mem_union_right _ (mem_image.mpr ⟨(h,i),mem_univ _,rfl⟩)
      simp [m]
    have subset : C.erase (c h) ⊆ V := fun x hx => mem_union_left _ (mem_erase.mp hx).2
    have size : C.card = 6 := by rw [show C = univ.image c from rfl,card_image_of_injective _ ci]; simp
    have cm : c h ∈ C := mem_image_of_mem _ (mem_univ _)
    simp_rw [val]
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr subset,card_erase_of_mem cm,size]
    norm_num
  have erase (z) : (∑ h, t h * spill h z) =
      ∑ h, if c h = z then t h else 0 := by
    have zero := cancel (fun x => if x = z then 1 else 0)
    dsimp only [spill]
    simp_rw [occ_sum,mul_sub]
    rw [sum_sub_distrib,zero]
    have part (h) : t h * required h z =
        t h * (if z ∈ C then 1 else 0) - (if c h = z then t h else 0) := by
      by_cases e : c h = z
      · have hz : z ∈ C := mem_image.mpr ⟨h,mem_univ _,e⟩
        simp [required,e,hz]
      · simp [required,mem_erase,e,Ne.symm e]
    simp_rw [part]
    rw [sum_sub_distrib,← sum_mul,total,zero_mul,zero_sub,zero_sub,neg_neg]
  have abs_part (z) : |∑ h, if c h = z then t h else 0| =
      ∑ h, if c h = z then |t h| else 0 := by
    by_cases hz : ∃ h, c h = z
    · obtain ⟨h,rfl⟩ := hz
      simp [ci.eq_iff]
    · push Not at hz
      simp [hz]
  have v (h) : c h ∈ V := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have net : ∑ h, |t h| * 2 = ∑ h, |t h| := by
    calc
      _ = ∑ h, ∑ z ∈ V, |t h| * spill h z := sum_congr rfl fun h _ => by rw [← mul_sum,mass]
      _ = ∑ z ∈ V, ∑ h, if c h = z then |t h| else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => by rw [separate,erase,abs_part]
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun h _ => by simp [v h]
  rw [← sum_mul] at net
  have eq : ∑ h, |t h| = 0 := by linarith only [net]
  exact fun h => abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (t i))).mp eq h (mem_univ _))
theorem grid_trade (L : Fin 6 → Equiv.Perm (Fin 7)) (f : Fin 7 → Fin 7 → ℚ)
    (t : Fin 6 → ℚ) (vanish : ∀ i j, (∑ h, if L h i = j then t h else 0) = 0) :
    (∑ h, t h * ∑ i, f i (L h i)) = 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  calc
    _ = ∑ h, ∑ j, (if L h i = j then t h else 0) * f i j :=
      sum_congr rfl fun h _ => by simp [ite_mul]
    _ = _ := by
      rw [sum_comm]
      exact sum_eq_zero fun j _ => by rw [← sum_mul,vanish,zero_mul]
theorem three_trades (X Y Z W : Fin 7 → ℚ)
    (P S : Fin 6 → Equiv.Perm (Fin 7))
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (dual : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (sep : ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
      (∀ f : ℚ → ℚ, ∑ h, t h * ∑ i, f (Z i + Y (P h i)) = 0) → ∀ h, t h = 0) :
    let independent := fun L : Fin 6 → Equiv.Perm (Fin 7) =>
      ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
        (∀ i j, (∑ h, if L h i = j then t h else 0) = 0) → ∀ h, t h = 0
    independent P ∧ independent S ∧ independent (fun h => (P h).symm.trans (S h)) := by
  refine ⟨?_,?_,?_⟩
  · intro t total vanish
    exact sep t total fun f => grid_trade P (fun i j => f (Z i + Y j)) t vanish
  · intro t total vanish
    apply sep t total
    intro f
    have eq (h i) : Z i + Y (P h i) = Z i - X i + (X (S h i) + Y (S h i)) := by
      linarith only [add h i]
    simp_rw [eq]
    exact grid_trade S (fun i j => f (Z i - X i + (X j + Y j))) t vanish
  · intro t total vanish
    apply sep t total
    intro f
    let E := fun h => (P h).symm.trans (S h)
    have eq (h) : (∑ i, f (Z i + Y (P h i))) =
        ∑ i, f (Z ((P h).symm i) + Y i) := by
      rw [← Equiv.sum_comp (P h) (fun i => f (Z ((P h).symm i) + Y i))]
      simp
    simp_rw [eq]
    have transform (h i) : Z ((P h).symm i) + Y i =
        Z (E h i) + W (E h i) - W i + Y i := by
      have z := dual h ((P h).symm i)
      rw [Equiv.apply_symm_apply] at z
      simp only [E,Equiv.trans_apply]
      linarith only [z]
    simp_rw [transform]
    exact grid_trade E (fun i j => f (Z j + W j - W i + Y i)) t vanish
end J

namespace J
open Finset Function Module
open scoped Classical
theorem forced_pair (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (T : Finset (Fin 6)) (a b : ℚ)
    (pair : ∀ h ∈ T, ∃ i j, i ≠ j ∧ u h i = a ∧ u h j = b) :
    T.card ≤ 4 ∧
    (2 ≤ T.card → ∃ r s : Fin 6, r ∉ T ∧ s ∉ T ∧ r ≠ s ∧ c r = a ∧ c s = b) := by
  by_cases size : 2 ≤ T.card
  · obtain ⟨h,hh,k,hk,ne⟩ := one_lt_card.mp size
    obtain ⟨i,j,ij,hi,hj⟩ := pair h hh
    obtain ⟨v,w,vw,kv,kw⟩ := pair k hk
    have diff : a ≠ b := by
      intro eq
      exact apart h k ne i (Or.inr ⟨i,j,ij,rfl,hj.trans (eq.symm.trans hi.symm)⟩)
        ⟨v,kv.trans hi.symm⟩
        (Or.inr ⟨v,w,vw,kv.trans hi.symm,kw.trans (eq.symm.trans hi.symm)⟩)
    have target (i j) (e : u h i = u k j) : ∃ t, c t = u h i := by
      by_contra! no
      exact apart h k ne i (Or.inl no) ⟨j,e.symm⟩ (Or.inl no)
    obtain ⟨r,hr⟩ := target i v (hi.trans kv.symm)
    obtain ⟨s,hs⟩ := target j w (hj.trans kw.symm)
    have ca := hr.trans hi
    have cb := hs.trans hj
    have rs : r ≠ s := fun e => diff (ca.symm.trans ((congrArg c e).trans cb))
    have nr : r ∉ T := by
      intro yes
      obtain ⟨m,_,_,hm,_⟩ := pair r yes
      exact (cover r r).mp ⟨m,hm.trans ca.symm⟩ rfl
    have ns : s ∉ T := by
      intro yes
      obtain ⟨_,m,_,_,hm⟩ := pair s yes
      exact (cover s s).mp ⟨m,hm.trans cb.symm⟩ rfl
    have bound : 1 < (univ \ T).card := one_lt_card.mpr
      ⟨r,mem_sdiff.mpr ⟨mem_univ _,nr⟩,s,mem_sdiff.mpr ⟨mem_univ _,ns⟩,rs⟩
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at bound
    exact ⟨by omega,fun _ => ⟨r,s,nr,ns,rs,ca,cb⟩⟩
  · exact ⟨by omega,fun h => (size h).elim⟩
theorem two_cut (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (L : Fin 6 → Equiv.Perm (Fin 7))
    (F : Fin 6 → Equiv.Perm (Fin 7)) (a b : Fin 7 → ℚ)
    (form : ∀ h i, u h (F h i) = a i + b (L h i))
    (i j : Fin 7) (ij : i ≠ j) (closed : ∀ h, L h i ∈ ({i,j} : Finset (Fin 7)) ∧
      L h j ∈ ({i,j} : Finset (Fin 7))) :
    let T := univ.filter fun h => L h i = i
    2 ≤ T.card ∧ T.card ≤ 4 ∧
    ∃ r s t v : Fin 6, r ∉ T ∧ s ∉ T ∧ r ≠ s ∧ t ∈ T ∧ v ∈ T ∧ t ≠ v ∧
      c r + c s = c t + c v ∧
      (∀ h ∈ T, u h (F h i) = c r ∧ u h (F h j) = c s) ∧
      (∀ h ∉ T, u h (F h i) = c t ∧ u h (F h j) = c v) := by
  intro T
  have stay (h) (hh : h ∈ T) : u h (F h i) = a i + b i ∧ u h (F h j) = a j + b j := by
    have e := (mem_filter.mp hh).2
    have f : L h j = j := by
      rcases mem_insert.mp (closed h).2 with f | f
      · exact (ij ((L h).injective (e.trans f.symm))).elim
      · exact mem_singleton.mp f
    rw [form,form,e,f]
    exact ⟨rfl,rfl⟩
  have flip (h) (hh : h ∉ T) : u h (F h i) = a i + b j ∧ u h (F h j) = a j + b i := by
    have e : L h i = j := by
      rcases mem_insert.mp (closed h).1 with f | f
      · exact (hh (mem_filter.mpr ⟨mem_univ _,f⟩)).elim
      · exact mem_singleton.mp f
    have f : L h j = i := by
      rcases mem_insert.mp (closed h).2 with f | f
      · exact f
      · exact (ij ((L h).injective (e.trans (mem_singleton.mp f).symm))).elim
    rw [form,form,e,f]
    exact ⟨rfl,rfl⟩
  obtain ⟨lo,diagonal⟩ := forced_pair u c cover apart T (a i + b i) (a j + b j)
    (fun h hh => ⟨_,_,(F h).injective.ne ij,stay h hh⟩)
  obtain ⟨hi,cross⟩ := forced_pair u c cover apart (univ \ T) (a i + b j) (a j + b i)
    (fun h hh => ⟨_,_,(F h).injective.ne ij,flip h (mem_sdiff.mp hh).2⟩)
  have count : (univ \ T).card = 6 - T.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  obtain ⟨r,s,nr,ns,rs,cr,cs⟩ := diagonal (by omega)
  obtain ⟨t,v,nt,nv,tv,ct,cv⟩ := cross (by omega)
  simp only [mem_sdiff,mem_univ,true_and,not_not] at nt nv
  refine ⟨by omega,lo,r,s,t,v,nr,ns,rs,nt,nv,tv,?_⟩
  rw [cr,cs,ct,cv]
  exact ⟨by ring,stay,flip⟩
end J

namespace J
open Finset Function Module
open scoped Classical
theorem no_rectangle (P : Fin 6 → Equiv.Perm (Fin 7))
    (ind : ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
      (∀ i j, (∑ h, if P h i = j then t h else 0) = 0) → ∀ h, t h = 0)
    (a b c d : Fin 6) (ab : a ≠ b)
    (switches : ∀ i, (P a i = P b i ∧ P c i = P d i) ∨
      (P a i = P c i ∧ P b i = P d i)) : a = c := by
  let δ := fun h k : Fin 6 => if h=k then (1:ℚ) else 0
  let t := fun h => δ h a - δ h b - δ h c + δ h d
  have zero : ∑ h, t h = 0 := by
    simp [t,δ,sum_sub_distrib,sum_add_distrib]
  have val (i j k) : (∑ h, if P h i = j then δ h k else 0) =
      (if P k i = j then (1:ℚ) else 0) := by
    rw [sum_eq_single k]
    · simp [δ]
    · intro l _ lk
      simp [δ,lk]
    · simp
  have rel (i j) : (∑ h, if P h i = j then t h else 0) = 0 := by
    have expand (h : Fin 6) :
        (if P h i = j then t h else 0) =
          (if P h i = j then δ h a else 0) - (if P h i = j then δ h b else 0) -
          (if P h i = j then δ h c else 0) + (if P h i = j then δ h d else 0) := by
      by_cases e : P h i = j <;> simp [t,e]
    simp_rw [expand]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,val,val,val,val]
    rcases switches i with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] <;> ring
  have h := ind t zero rel a
  by_contra ac
  by_cases ad : a = d
  · subst d
    norm_num [t,δ,ab,ac] at h
  · norm_num [t,δ,ab,ac,ad] at h
end J

namespace J
open Finset Function
open scoped Classical
structure Match (P S : Fin 6 → Equiv.Perm (Fin 7)) (X Y Z W : Fin 7 → ℚ)
    (c : Fin 6 → ℚ) : Prop where
  add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)
  dual : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)
  xi : Injective X
  yi : Injective Y
  zi : Injective Z
  wi : Injective W
  diff : Injective (fun i => X i - Z i)
  sz : 6 ≤ (univ.image fun i => X i + Y i).card
  ci : Injective c
  cover : ∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h
  apart :
    let u := fun h i => Z i + Y (P h i)
    ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False
end J

namespace J.Projection
open Function
open scoped Classical
abbrev H := Fin 6
abbrev I := Fin 7
end J.Projection

namespace J.Cut
open Finset Function Projection
abbrev Fam := H → Equiv.Perm I
abbrev Seq := I → ℚ
def stable (S : Fam) (T : Finset I) : Prop := ∀ h i, S h i ∈ T ↔ i ∈ T
end J.Cut

namespace J.Cut.Exchange
open Finset Function Projection
open scoped Classical
def Collision (f : Seq) := ∃ i j, i ≠ j ∧ f i = f j
theorem collision_iff {f : Seq} : Collision f ↔ ¬Injective f := by
  constructor
  · rintro ⟨i,j,ne,e⟩ h
    exact ne (h e)
  · intro h
    by_contra n
    exact h fun i j e => Classical.byContradiction fun ne => n ⟨i,j,ne,e⟩
end J.Cut.Exchange

namespace J.Cut.Marked
open Finset Function Projection
open scoped Classical
abbrev Picks := H → H → I
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ}
theorem choose_marks (m : Match P S X Y Z W c) :
    ∃ d : Picks, (∀ h, d h h = 0) ∧ (∀ h, Set.InjOn (d h) ↑(univ.erase h)) ∧
      ∀ h j, j ≠ h → Z (d h j) + Y (P h (d h j)) = c j := by
  have ex (h j : H) : ∃ i : I, (h = j → i = 0) ∧ (j ≠ h → Z i + Y (P h i) = c j) := by
    by_cases e : j = h
    · exact ⟨0,fun _ => rfl,fun ne => (ne e).elim⟩
    obtain ⟨i,hi⟩ := (m.cover h j).mpr e
    exact ⟨i,fun v => (e v.symm).elim,fun _ => hi⟩
  choose d z fit using ex
  refine ⟨d,fun h => z h h rfl,?_,fit⟩
  intro h i hi j hj eq
  apply m.ci
  rw [← fit h i (mem_erase.mp hi).1,← fit h j (mem_erase.mp hj).1,eq]
def H1 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ),
    let u := fun h i => Z i + Y (P h i)
    let U := fun i => X i + Y i
    (∀ h i,X i + Y (P h i)=U (S h i))∧
    (∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧
    Injective X∧Injective Y∧Injective Z∧Injective W∧
    Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧
    (∀ h j,(∃ i,u h i=c j)↔j≠h)∧
    (∀ h g,h≠g→∀ i,
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i) →
      (∃ b,u g b=u h i) →
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧
    P 0=Equiv.refl _∧S 0=Equiv.refl _∧
    (∀ h i,(P h i).val < 2↔i.val < 2)∧
    (∀ i,P 1 i=i↔i.val < 3)∧
    (∀ i j:Fin 7,i < j→(i.val < 2↔j.val < 2) →
      (i.val < 3↔j.val < 3)→X i < X j)∧
    18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧
    (∀ t:Fin 6→ℚ,∑ h,t h=0 →
      (∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧
    let F := fun h g => univ.filter fun i => P h i=P g i
    let D := fun h g => univ.filter fun i => P h i≠P g i
    (∀ h g,h≠g →
      let C := ((univ.erase h).erase g).image c
      Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧
      (C \ (F h g).image (u h)).card=(D h g).card - 3)∧
    (∃! p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧
    let A := univ.filter fun h => P h 0=0
    2 ≤ A.card∧A.card ≤ 4∧
    ∃ r s t v:Fin 6,r ∉ A∧s ∉ A∧r≠s∧t ∈ A∧v ∈ A∧t≠v∧
      c r + c s=c t + c v∧
      (∀ h ∈ A,u h 0=c r∧u h 1=c s)∧
      (∀ h ∉ A,u h 0=c t∧u h 1=c v)
def two : Finset I := univ.filter fun i => i.val < 2
end J.Cut.Marked

namespace J.Cut.Marked
open Finset Function Projection
open scoped Classical
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ}
def marked_at (d : Picks) (h : H) (i : I) : Prop := ∃ j, j ≠ h ∧ d h j = i
def placement (P S : Fam) (d : Picks) : Prop :=
  (∀ h, d h h = 0) ∧
  (∀ h, Set.InjOn (d h) ↑(univ.erase h)) ∧
  (∀ h k j, j ≠ h → j ≠ k →
    (d h j = d k j ↔ P h (d h j) = P k (d k j)) ∧
    (S h (d h j) = S k (d k j) → d h j = d k j)) ∧
  (∀ h k i, h ≠ k → P h i = P k i → marked_at d h i ∨ marked_at d k i) ∧
  (∀ h k i j l, j ≠ h → l ≠ k → d h j = i → d k l = i → P h i = P k i → j = l)
theorem placements (m : Match P S X Y Z W c) (d : Picks)
    (diag : ∀ h, d h h = 0) (inj : ∀ h, Set.InjOn (d h) ↑(univ.erase h))
    (fit : ∀ h j, j ≠ h → Z (d h j) + Y (P h (d h j)) = c j) :
    placement P S d := by
  refine ⟨diag,inj,?_,?_,?_⟩
  · intro h k j jh jk
    have e := (fit h j jh).trans (fit k j jk).symm
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro v
      exact m.yi (add_left_cancel ((congrArg (fun a => Z a + Y (P h (d h j))) v.symm).trans e))
    · intro v
      rw [v] at e
      exact m.zi (add_right_cancel e)
    · intro v
      have w := m.add h (d h j)
      rw [v,← m.add k (d k j)] at w
      apply m.diff
      dsimp only
      linarith only [e,w]
  · intro h k i ne same
    have eq : Z i + Y (P k i) = Z i + Y (P h i) := by rw [same]
    by_contra! no
    have bad (g) (n : ¬marked_at d g i) (e : Z i + Y (P g i) = Z i + Y (P h i)) :
        (∀ j, c j ≠ Z i + Y (P h i)) ∨
        ∃ a b, a ≠ b ∧ Z a + Y (P g a) = Z i + Y (P h i) ∧
          Z b + Y (P g b) = Z i + Y (P h i) := by
      by_cases miss : ∀ j, c j ≠ Z i + Y (P h i)
      · exact .inl miss
      push Not at miss
      obtain ⟨j,hj⟩ := miss
      have ng := (m.cover g j).mp ⟨i,e.trans hj.symm⟩
      exact .inr ⟨d g j,i,fun w => n ⟨j,ng,w⟩,(fit g j ng).trans hj,e⟩
    exact m.apart h k ne i (bad h no.1 rfl) ⟨i,eq⟩ (bad k no.2 eq)
  intro h k i j l jh lk a b e
  apply m.ci
  rw [← fit h j jh,← fit k l lk,a,b,e]
end J.Cut.Marked

namespace DiffWalk
abbrev Link := Nat × Nat
def d (a i j : Nat) := a * 49 + 7*i + j
def rev (x : Nat) := d (x/49) (x%7) (x/7%7)
def turn (x y : Nat) : Link :=
  (x/7*7+y/7%7, x/49*49+x%7*7+y%7)
def clash (x y : Nat) : Bool :=
  x != y && x/49 == y/49 && (x%7 == y%7 || x/7 == y/7)
def pair (mode A B C a b c x y z : Nat) : Link :=
  if mode == 0 then
    if a == x then (d B b y,d C c z) else (0,0)
  else if mode == 1 then
    if b == y then (d A a x,d C c z) else (0,0)
  else if c == z then (d A a x,d B y b) else (0,0)
def code (m e : Nat) := (m >>> (7*e)) % 128
def tag (m e : Nat) := code m e % 8
def target (m e : Nat) := code m e / 8 % 8
def unique (m e : Nat) := code m e / 64
def base (m t e f : Nat) : Link :=
  let i := e/7
  let j := e%7
  let k := tag m e
  let h := target m e
  let a := f/7
  let b := f%7
  let c := tag m f
  let g := target m f
  if e < 49 ∧ f < 49 ∧ k < 7 ∧ c < 7 then
    if t < 3 then pair t 0 1 4 i j k a b c
    else if t == 11 then
      if k == c && unique m e == 1 && unique m f == 1 then
        (d 2 i a, d 6 b j)
      else (0,0)
    else if h < 6 ∧ g < 6 then
      if t < 6 then pair (t-3) 2 1 5 i j h a b g
      else pair (t-6) 5 3 4 h i k g a c
    else (0,0)
  else (0,0)
def readLink (m w : Nat) : Link :=
  let a := (w - 16)/2
  let p := base m (a%12) (a/12/49) (a/12%49)
  if w%2 == 0 then p else (p.2,p.1)
def step (m w : Nat) (s : List Link) : List Link :=
  match w,s with
  | 1, a::b::r => if b.2 == a.1 then (b.1,a.2)::r else []
  | 2, a::r => if a.1/49 == a.2/49 then turn a.1 a.2::r else []
  | 3, a::r => (a.2,a.1)::r
  | 4, a::r => (rev a.1,rev a.2)::r
  | _, _ => readLink m w :: s
def run (m : Nat) : Nat → Nat → List Link → Bool
  | 0, _, _ => false
  | n+1, w, s =>
    if w == 0 then
      match s with
      | [] => false
      | p::_ => clash p.1 p.2
    else run m n (w >>> 16) (step m (w%65536) s)
def test (m v : Nat) := run m 70 v []
structure Model (m : Nat) (V : Type) where
  val : Nat → V
  law : ∀ t e f, val (base m t e f).1 = val (base m t e f).2
  inv : ∀ i j, val i = val j → val (rev i) = val (rev j)
  rect : ∀ i j, i/49 = j/49 → val i = val j →
    val (turn i j).1 = val (turn i j).2
  sep : ∀ i j, clash i j = true → val i ≠ val j
namespace Model
variable {m : Nat} {V : Type} (a : Model m V)
def Good (p : Link) := a.val p.1 = a.val p.2
def Stack : List Link → Prop
  | [] => True
  | p::r => a.Good p ∧ Stack r
theorem start (w : Nat) : a.Good (readLink m w) := by
  unfold readLink
  dsimp only
  split
  · exact a.law _ _ _
  · exact (a.law _ _ _).symm
theorem advance (s : List Link) (h : a.Stack s) (w : Nat) :
    a.Stack (step m w s) := by
  unfold step
  split
  · simp only [Stack,Good] at h
    split
    · exact ⟨h.2.1.trans ((congrArg a.val (eq_of_beq (by assumption))).trans h.1),h.2.2⟩
    · exact True.intro
  · simp only [Stack,Good] at h
    split
    · exact ⟨a.rect _ _ (eq_of_beq (by assumption)) h.1,h.2⟩
    · exact True.intro
  · simp only [Stack,Good] at h
    exact ⟨h.1.symm,h.2⟩
  · simp only [Stack,Good] at h
    exact ⟨a.inv _ _ h.1,h.2⟩
  · exact ⟨a.start _,h⟩
theorem safe (n w : Nat) (s : List Link) (h : a.Stack s) :
    run m n w s = true → False := by
  induction n generalizing w s with
  | zero => intro b; contradiction
  | succ n ih =>
    rw [run.eq_def]
    dsimp only
    split
    · cases s with
      | nil => intro b; contradiction
      | cons p r =>
        simp only [Stack,Good] at h
        exact fun b => a.sep _ _ b h.1
    · exact ih _ _ (a.advance s h _)
include a in
theorem sound (v : Nat) (h : test m v = true) : False :=
  a.safe 70 v [] True.intro h
end Model
end DiffWalk

namespace DiffWalk
structure Arithmetic (V : Type) where
  sum : V → V → V
  sub : V → V → V
  reverse : ∀ a b c d, sub a b = sub c d → sub b a = sub d c
  swap : ∀ a b c d, sub a b = sub c d → sub a c = sub b d
  cancel : ∀ a b c, sub a b = sub a c → b = c
  sameL : ∀ a b c, sub (sum a b) (sum a c) = sub b c
  sameR : ∀ a b c, sub (sum b a) (sum c a) = sub b c
  cross : ∀ a b c d, sum a b = sum c d → sub a c = sub d b
variable {V : Type} {m : Nat} {A : Arithmetic V}
structure Labelling (m : Nat) (A : Arithmetic V) where
  f : Nat → Nat → V
  inj : ∀ a i j, i < 7 → j < 7 → f a i = f a j → i = j
  first : ∀ e, e < 49 → tag m e < 7 →
    A.sum (f 0 (e/7)) (f 1 (e%7)) = f 4 (tag m e)
  second : ∀ e, e < 49 → tag m e < 7 → target m e < 6 →
    A.sum (f 2 (e/7)) (f 1 (e%7)) = f 5 (target m e)
  third : ∀ e, e < 49 → tag m e < 7 → target m e < 6 →
    A.sum (f 5 (target m e)) (f 3 (e/7)) = f 4 (tag m e)
  extra : ∀ e g, e < 49 → g < 49 → tag m e < 7 → tag m e = tag m g →
    unique m e = 1 → unique m g = 1 →
    A.sum (f 2 (e/7)) (f 6 (e%7)) = A.sum (f 2 (g/7)) (f 6 (g%7))
namespace Labelling
variable (L : Labelling m A)
def val (n : Nat) := A.sub (L.f (n/49) (n/7%7)) (L.f (n/49) (n%7))
def Good (p : Link) := L.val p.1 = L.val p.2
theorem digit {i j : Nat} (a : Nat) (hi : i < 7) (hj : j < 7) :
    L.val (d a i j) = A.sub (L.f a i) (L.f a j) := by
  unfold val d
  have h : (a * 49 + 7 * i + j) / 49 = a := by omega
  have k : (a * 49 + 7 * i + j) / 7 % 7 = i := by omega
  have l : (a * 49 + 7 * i + j) % 7 = j := by omega
  rw [h,k,l]
theorem pair_ok (t i j k : Nat) {a b c x y z : Nat}
    (aa : a < 7) (ab : b < 7) (ac : c < 7) (ax : x < 7) (ay : y < 7) (az : z < 7)
    (p : A.sum (L.f i a) (L.f j b) = L.f k c)
    (q : A.sum (L.f i x) (L.f j y) = L.f k z) :
    L.Good (pair t i j k a b c x y z) := by
  unfold pair
  split
  · split
    · next e =>
        simp only [Good,L.digit j ab ay,L.digit k ac az,←p,←q,eq_of_beq e,A.sameL]
    · rfl
  · split
    · split
      · next e =>
          simp only [Good,L.digit i aa ax,L.digit k ac az,←p,←q,eq_of_beq e,A.sameR]
      · rfl
    · split
      · next e =>
          simp only [Good,L.digit i aa ax,L.digit j ay ab]
          apply A.cross
          rw [p,q,eq_of_beq e]
      · rfl
theorem decode (t e g : Nat) : L.Good (base m t e g) := by
  unfold base
  dsimp only
  split
  · next cond =>
    obtain ⟨he,hg,ht,hu⟩ := cond
    have ie : e/7 < 7 := by omega
    have ig : g/7 < 7 := by omega
    have je : e%7 < 7 := by omega
    have jg : g%7 < 7 := by omega
    split
    · exact L.pair_ok t 0 1 4 ie je ht ig jg hu (L.first e he ht) (L.first g hg hu)
    · split
      · split
        · next r =>
          simp only [Bool.and_eq_true, beq_iff_eq] at r
          simp only [Good,L.digit 2 ie ig,L.digit 6 jg je]
          exact A.cross _ _ _ _ (L.extra e g he hg ht r.1.1 r.1.2 r.2)
        · rfl
      · split
        · next h =>
          obtain ⟨p,q⟩ := h
          have u : target m e < 7 := by omega
          have v : target m g < 7 := by omega
          split
          · exact L.pair_ok _ 2 1 5 ie je u ig jg v (L.second e he ht p) (L.second g hg hu q)
          · exact L.pair_ok _ 5 3 4 u ie ht v ig hu (L.third e he ht p) (L.third g hg hu q)
        · rfl
  · rfl
theorem reverse (i j : Nat) (h : L.val i = L.val j) : L.val (rev i) = L.val (rev j) := by
  unfold rev
  rw [L.digit _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      L.digit _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  exact A.reverse _ _ _ _ h
theorem rect (i j : Nat) (h : i/49 = j/49) (e : L.val i = L.val j) :
    L.Good (turn i j) := by
  have key : i/7*7 + j/7%7 = d (i/49) (i/7%7) (j/7%7) := by unfold d; omega
  simp only [Good,turn,Nat.mul_comm (i%7) 7]
  change L.val (i/7*7+j/7%7) = L.val (d (i/49) (i%7) (j%7))
  rw [key,L.digit _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      L.digit _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  unfold val at e
  rw [←h] at e
  exact A.swap _ _ _ _ e
theorem sep (i j : Nat) (bad : clash i j = true) : L.val i ≠ L.val j := by
  simp only [clash, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,bne_iff_ne] at bad
  obtain ⟨⟨ne,axis⟩,ov⟩ := bad
  intro h
  unfold val at h
  rw [←axis] at h
  rcases ov with q|q
  · rw [←q] at h
    have k : i/7%7 = j/7%7 := L.inj _ _ _ (by omega) (by omega)
      (A.cancel _ _ _ (A.reverse _ _ _ _ h))
    omega
  · rw [←q] at h
    have k : i%7 = j%7 := L.inj _ _ _ (by omega) (by omega) (A.cancel _ _ _ h)
    omega
def model : Model m V := ⟨L.val,L.decode,L.reverse,L.rect,L.sep⟩
include L in
theorem exclude (v : Nat) (h : test m v = true) : False :=
  L.model.sound v h
end Labelling
end DiffWalk

namespace DiffWalk
abbrev Valid (n : Nat) (xs : List (Nat × Nat)) :=
  xs.all (fun z => run z.1 n z.2 []) = true
theorem join {n : Nat} {xs ys : List (Nat × Nat)}
    (a : Valid n xs) (b : Valid n ys) : Valid n (xs ++ ys) := by
  simp only [Valid,List.all_append,Bool.and_eq_true]
  exact ⟨a,b⟩
theorem noMember {n m : Nat} {V : Type} {A : Arithmetic V}
    {xs : List (Nat × Nat)} (v : Valid n xs) (L : Labelling m A) :
    m ∉ xs.map Prod.fst := by
  intro h
  obtain ⟨⟨x,w⟩,mem,eq⟩ := List.mem_map.mp h
  change x = m at eq
  subst x
  exact L.model.safe n w [] True.intro (List.all_eq_true.mp v _ mem)
end DiffWalk

namespace DiffWalk.Pruned
abbrev Menu := Nat × List Nat
abbrev Batch := Nat × Nat × List Menu
def union : List Nat → Nat
  | [] => 0
  | x::xs => x ||| union xs
def pool : List Menu → Nat
  | [] => 0
  | (_,xs)::rest => union xs ||| pool rest
theorem includes {i x : Nat} {L : List Nat} (h : x ∈ L) (b : x.testBit i = true) :
    (union L).testBit i = true := by
  induction L with
  | nil => contradiction
  | cons a t ih =>
    rw [union,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|h
    · exact .inl b
    exact .inr (ih h)
def outputs (must : Nat) : List Menu → Nat → Nat → List Nat
  | [], seen, m => if seen &&& must == must then [m] else []
  | (d,xs)::rest, seen, m =>
    if (seen ||| pool ((d,xs)::rest)) &&& must == must then
      xs.flatMap fun x => if seen &&& x == 0 then outputs must rest (seen ||| x) (m ^^^ (x*d)) else []
    else []
def available (must m : Nat) : List Menu → Nat → Nat → Prop
  | [], seen, a => seen &&& must = must ∧ a = m
  | (d,xs)::rest, seen, a => ∃ x ∈ xs, seen &&& x = 0 ∧
      available must m rest (seen ||| x) (a ^^^ (x*d))
theorem possible {must m b a : Nat} {xs : List Menu}
    (h : available must m xs b a) : (b ||| pool xs) &&& must = must := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases e : must.testBit i with
  | false => simp
  | true =>
    rw [Bool.and_true,Nat.testBit_or,Bool.or_eq_true]
    induction xs generalizing b a with
    | nil =>
      rw [available] at h
      have z := congrArg (fun n : Nat => n.testBit i) h.1
      exact Or.inl (by simpa only [Nat.testBit_and,e,Bool.and_true] using z)
    | cons r t ih =>
      obtain ⟨d,L⟩ := r
      rw [available] at h
      obtain ⟨x,hx,_,k⟩ := h
      rw [pool,Nat.testBit_or,Bool.or_eq_true]
      rcases ih k with y|y
      · rw [Nat.testBit_or,Bool.or_eq_true] at y
        exact y.elim Or.inl (fun j => .inr (.inl (includes hx j)))
      exact .inr (.inr y)
theorem mem {must m : Nat} (xs : List Menu) (b a : Nat)
    (h : available must m xs b a) : m ∈ outputs must xs b a := by
  induction xs generalizing b a with
  | nil =>
    simp only [available] at h
    simp [outputs,h.1,h.2]
  | cons v vs ih =>
    obtain ⟨d,z⟩ := v
    have f := possible h
    rw [available] at h
    obtain ⟨x,hx,e,t⟩ := h
    simp only [outputs, f, beq_self_eq_true, if_true]
    exact List.mem_flatMap.mpr ⟨x,hx,by simpa only [e, beq_self_eq_true, if_true] using ih _ _ t⟩
def collect (b : Batch) := outputs b.2.1 b.2.2 0 b.1
def replay : List Nat → List Nat → Bool
  | [], [] => true
  | m::ms, w::ws => run m 80 w [] && replay ms ws
  | _, _ => false
theorem checked {m : Nat} {V : Type} {A : Arithmetic V} (L : Labelling m A)
    {ms ws : List Nat} (ok : replay ms ws = true) : m ∉ ms := by
  induction ms generalizing ws with
  | nil => simp
  | cons a t ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [replay,Bool.and_eq_true] at ok
      intro h
      rcases List.mem_cons.mp h with e|mem'
      · subst a
        exact L.model.safe 80 w [] True.intro ok.1
      exact ih ok.2 mem'
def verify (D : List Batch) (w : List Nat) := replay (D.flatMap collect) w
theorem excluded {m : Nat} {V : Type} {A : Arithmetic V} (L : Labelling m A)
    {D : List Batch} {w : List Nat} (ok : verify D w = true) (b : Batch) (hb : b ∈ D) :
    ¬available b.2.1 m b.2.2 0 b.1 := by
  intro h
  exact checked L ok (List.mem_flatMap.mpr ⟨b,hb,mem _ _ _ h⟩)
end DiffWalk.Pruned

namespace DiffWalk
structure Rename where
  atIndex : Nat → Nat
  bound : ∀ i, i < 7 → atIndex i < 7
  inj : ∀ i j, i < 7 → j < 7 → atIndex i = atIndex j → i = j
structure Map4 where
  row : Rename
  col : Rename
  sym : Rename
  mark : Rename
namespace Map4
variable (p : Map4)
def axis (a : Nat) : Rename :=
  match a with
  | 1 | 6 => p.col
  | 4 => p.sym
  | 5 => p.mark
  | _ => p.row
def cell (e : Nat) := 7 * p.row.atIndex (e/7) + p.col.atIndex (e%7)
theorem coordinates {e : Nat} (h : e < 49) :
    p.cell e < 49 ∧ p.cell e / 7 = p.row.atIndex (e / 7) ∧
    p.cell e % 7 = p.col.atIndex (e % 7) := by
  have a := p.row.bound (e / 7) (by omega)
  have b := p.col.bound (e % 7) (by omega)
  unfold cell
  omega
structure Fits (m M : Nat) : Prop where
  first : ∀ e, e < 49 → tag m e < 7 →
    tag M (p.cell e) = p.sym.atIndex (tag m e)
  marked : ∀ e, e < 49 → tag m e < 7 → target m e < 6 →
    target M (p.cell e) < 6 ∧ target M (p.cell e) = p.mark.atIndex (target m e)
  single : ∀ e, e < 49 → tag m e < 7 → unique m e = 1 → unique M (p.cell e) = 1
variable {p} {m M : Nat} {V : Type} {A : Arithmetic V}
theorem Fits.bound (h : p.Fits m M) {e : Nat} (a : e < 49) (b : tag m e < 7) :
    tag M (p.cell e) < 7 := by
  rw [h.first e a b]
  exact p.sym.bound _ b
def pull (h : p.Fits m M) (L : Labelling M A) : Labelling m A where
  f a i := L.f a ((p.axis a).atIndex i)
  inj a i j hi hj eq := (p.axis a).inj i j hi hj
    (L.inj _ _ _ ((p.axis a).bound i hi) ((p.axis a).bound j hj) eq)
  first e a b := by
    obtain ⟨c,r,s⟩ := p.coordinates a
    have eq := L.first _ c (h.bound a b)
    rw [r,s,h.first e a b] at eq
    exact eq
  second e a b d := by
    obtain ⟨c,r,s⟩ := p.coordinates a
    obtain ⟨f,g⟩ := h.marked e a b d
    have eq := L.second _ c (h.bound a b) f
    rw [r,s,g] at eq
    exact eq
  third e a b d := by
    obtain ⟨c,r,_⟩ := p.coordinates a
    obtain ⟨f,g⟩ := h.marked e a b d
    have eq := L.third _ c (h.bound a b) f
    rw [r,g,h.first e a b] at eq
    exact eq
  extra e f a c b d u v := by
    obtain ⟨i,r,s⟩ := p.coordinates a
    obtain ⟨j,t,w⟩ := p.coordinates c
    have k : tag m f < 7 := d ▸ b
    have g : tag M (p.cell e) = tag M (p.cell f) := by
      rw [h.first e a b,h.first f c k,d]
    have eq := L.extra _ _ i j (h.bound a b) g (h.single _ a b u) (h.single _ c k v)
    rw [r,s,t,w] at eq
    exact eq
theorem forbidden {xs : List (Nat × Nat)} {n : Nat} (ok : Valid n xs)
    (L : Labelling M A) (mem : m ∈ xs.map Prod.fst) (h : p.Fits m M) : False :=
  noMember ok (pull h L) mem
end Map4
end DiffWalk

namespace DiffWalk.Pruned
def Closed (D : List Batch) : Prop :=
  ∀ b ∈ D, ∀ {m : Nat} {V : Type} {A : Arithmetic V}, Labelling m A →
    ¬available b.2.1 m b.2.2 0 b.1
theorem close {D : List Batch} {w : List Nat} (h : verify D w = true) : Closed D := by
  intro b hb m V A L
  exact excluded L h b hb
theorem combine {D E : List Batch} (a : Closed D) (b : Closed E) : Closed (D ++ E) := by
  intro x hx m V A L
  rcases List.mem_append.mp hx with k|k
  · exact a x k L
  exact b x k L
theorem smaller {D : List Batch} (h : Closed D) (b : Batch) (hb : b ∈ D)
    {m M : Nat} {V : Type} {A : Arithmetic V} (L : Labelling M A)
    {p : Map4} (k : p.Fits m M) : ¬available b.2.1 m b.2.2 0 b.1 :=
  h b hb (Map4.pull k L)
end DiffWalk.Pruned

namespace DiffWalk.Cat
open Pruned
def flag (i : Nat) : Nat := 1 <<< i
def entry (n h i : Nat) : Nat := (n >>> (6*(7*h+i))) % 64
def col (n h i : Nat) := entry n h i % 8
def rank (n h i : Nat) := entry n h i / 8
def loc (n h i : Nat) := 7*i + col n h i
def axes (n h i : Nat) : Nat := flag i ||| flag (7+col n h i) ||| flag (14+rank n h i)
def flags (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => (if f k then flag k else 0) ||| flags f k
def own (n e : Nat) : Nat := flags (fun h => col n h (e/7) == e%7) 6
def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => f k && every f k
def someAt (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k+1 => f k || someAt f k
def single (x : Nat) : Bool := x &&& (x-1) == 0
def visit (n j : Nat) (xs : List Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, x => xs.contains x
  | k+1, busy, seen, rep, x =>
    let h := 5-k
    if seen &&& flag h != 0 then visit n j xs k busy seen rep x
    else every (fun i =>
      let a := axes n h i
      if busy &&& a != 0 then true else
      let e := loc n h i
      let o := own n e
      if o &&& flag j != 0 then true else
      let r := rep ||| (seen &&& o)
      if single r then visit n j xs k (busy ||| a) (seen ||| o) r (x ||| flag (7*e))
      else true) 7
def menus (n must : Nat) : List Menu → Nat → Bool
  | [], used => must == 0 || used == 63
  | (d,xs)::rest, used =>
    let j := 7-d/8
    j < 6 && d == 8*(7-j) && used &&& flag j == 0 &&
      visit n j xs 6 0 (flag j) 0 0 && (xs.isEmpty || menus n must rest (used ||| flag j))
def primary (n b e : Nat) : Bool :=
  let t := tag b e
  t == 7 || (target b e == 7 &&
    someAt (fun h => col n h (e/7) == e%7 && rank n h (e/7) == t) 6 &&
    (unique b e != 1 || single (flags (fun i => rank n 0 i == t) 7)))
def mandatory (n m e : Nat) : Bool :=
  let v := code m e
  v == 0 || (v == 1 && !(single (own n e)))
def valid (n : Nat) (b : Batch) : Bool :=
  menus n b.2.1 b.2.2 0 && (b.2.1 >>> 343 == 0) &&
  every (fun e => primary n b.1 e && mandatory n b.2.1 e) 49
def zip : List Nat → List Batch → Bool
  | [], [] => true
  | n::ns, b::bs => valid n b && zip ns bs
  | _, _ => false
end DiffWalk.Cat

namespace DiffWalk.Cat
open Pruned
theorem bitFlag (i j : Nat) : (flag i).testBit j = true ↔ i = j := by
  simp only [flag,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
theorem bitFlags (f : Nat → Bool) (k j : Nat) :
    (flags f k).testBit j = true ↔ j < k ∧ f j = true := by
  induction k with
  | zero => simp [flags]
  | succ k ih =>
    simp only [flags,Nat.testBit_or,Bool.or_eq_true,ih]
    by_cases e : k = j
    · subst k
      cases v : f j <;> simp [bitFlag]
    cases v : f k <;> simp [bitFlag,e] <;> omega
theorem bitOwn (n e j : Nat) :
    (own n e).testBit j = true ↔ j < 6 ∧ col n j (e/7) = e%7 := by
  rw [own,bitFlags,beq_iff_eq]
theorem bitAxes (n h i j : Nat) :
    (axes n h i).testBit j = true ↔
      (i = j ∨ 7+col n h i = j) ∨ 14+rank n h i = j := by
  simp only [axes,Nat.testBit_or,Bool.or_eq_true,bitFlag]
theorem disjoint {x y : Nat} :
    x &&& y = 0 ↔ ∀ i, x.testBit i = true → y.testBit i = true → False := by
  constructor
  · intro h i a b
    have z := congrArg (fun n : Nat => n.testBit i) h
    simp [a,b] at z
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  cases hx : x.testBit i <;> cases hy : y.testBit i
    <;> first | exact (h i hx hy).elim | simp [hx,hy]
theorem andFlag (x j : Nat) :
    x &&& flag j = 0 ↔ x.testBit j = false := by
  simp only [disjoint, bitFlag]
  constructor
  · intro h
    cases t : x.testBit j
    · rfl
    exact (h j t rfl).elim
  rintro t i b rfl
  rw [t] at b
  contradiction
theorem ofEvery {f : Nat → Bool} {k : Nat}
    (p : every f k = true) (i) (hi : i < k) : f i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [every,Bool.and_eq_true] at p
    by_cases h : i = k
    · exact h.symm ▸ p.1
    exact ih p.2 (by omega)
theorem ofSome {f : Nat → Bool} {k : Nat}
    (p : someAt f k = true) : ∃ i, i < k ∧ f i = true := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [someAt,Bool.or_eq_true] at p
    rcases p with a|a
    · exact ⟨k,Nat.lt_succ_self k,a⟩
    obtain ⟨i,hi,b⟩ := ih a
    exact ⟨i,Nat.lt_succ_of_lt hi,b⟩
theorem single_of_unique {x : Nat}
    (h : ∀ i k, x.testBit i = true → x.testBit k = true → i = k) : single x = true := by
  by_cases hx : x = 0
  · rw [hx]; rfl
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hx
  have eq : x = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases e : i = k
    · rw [← e,hi,Nat.testBit_two_pow_self]
    rw [Nat.testBit_two_pow_of_ne e]
    cases q : x.testBit k with
    | false => rfl
    | true => exact (e (h i k hi q)).elim
  rw [single,eq,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self,beq_self_eq_true]
theorem flags_single {f : Nat → Bool} {i j : Nat}
    (h : single (flags f 7) = true)
    (hi : i < 7) (hj : j < 7) (a : f i = true) (b : f j = true) : i = j := by
  have small : flags f 7 < 2^7 := by
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    cases q : (flags f 7).testBit k with
    | false => rfl
    | true => exact (Nat.not_lt_of_ge hk ((bitFlags f 7 k).mp q).1).elim
  have table : ∀ x : Fin 128, single x.val = true → ∀ a b : Fin 7,
      x.val.testBit a.val = true → x.val.testBit b.val = true → a = b := by decide +kernel
  exact congrArg Fin.val (table ⟨_,small⟩ h ⟨i,hi⟩ ⟨j,hj⟩
    ((bitFlags _ _ _).mpr ⟨hi,a⟩) ((bitFlags _ _ _).mpr ⟨hj,b⟩))
end DiffWalk.Cat

namespace DiffWalk.Cat.Fast
open Pruned
def rows (f : Nat → Bool) : Bool := f 6 && (f 5 && (f 4 && (f 3 && (f 2 && (f 1 && f 0)))))
def visit (n j : Nat) (xs : List Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, x => xs.contains x
  | k+1, busy, seen, rep, x =>
    let h := 5-k
    bif Nat.beq (Nat.land seen (flag h)) 0 then
      rows (fun i =>
        let a := axes n h i
        bif Nat.beq (Nat.land busy a) 0 then
          let e := loc n h i
          let o := own n e
          bif Nat.beq (Nat.land o (flag j)) 0 then
            let r := Nat.lor rep (Nat.land seen o)
            bif Nat.beq (Nat.land r (Nat.sub r 1)) 0 then
              visit n j xs k (Nat.lor busy a) (Nat.lor seen o) r (Nat.lor x (flag (7*e)))
            else true
          else true
        else true)
    else visit n j xs k busy seen rep x
def menus (n must : Nat) : List Menu → Nat → Bool
  | [], used => must == 0 || used == 63
  | (d,xs)::rest, used =>
    let j := 7-d/8
    j < 6 && d == 8*(7-j) && used &&& flag j == 0 &&
      visit n j xs 6 0 (flag j) 0 0 && (xs.isEmpty || menus n must rest (used ||| flag j))
def valid (n : Nat) (b : Batch) : Bool :=
  menus n b.2.1 b.2.2 0 && (b.2.1 >>> 343 == 0) &&
  every (fun e => primary n b.1 e && mandatory n b.2.1 e) 49
def zip : List Nat → List Batch → Bool
  | [], [] => true
  | n::ns, b::bs => valid n b && zip ns bs
  | _, _ => false
end DiffWalk.Cat.Fast

namespace DiffWalk.Cat.Fast
open Pruned
theorem append {ns ms : List Nat} {bs cs : List Batch} (a : zip ns bs = true)
    (b : zip ms cs = true) : zip (ns ++ ms) (bs ++ cs) = true := by
  induction ns generalizing bs with
  | nil =>
    cases bs with
    | nil => exact b
    | cons => contradiction
  | cons n ns ih =>
    cases bs with
    | nil => contradiction
    | cons c cs =>
      rw [zip,Bool.and_eq_true] at a
      rw [List.cons_append,List.cons_append,zip,Bool.and_eq_true]
      exact ⟨a.1,ih a.2⟩
theorem split (k : Nat) (ns : List Nat) (bs : List Batch)
    (a : zip (ns.take k) (bs.take k) = true)
    (b : zip (ns.drop k) (bs.drop k) = true) : zip ns bs = true := by
  simpa only [List.take_append_drop] using append a b
end DiffWalk.Cat.Fast

namespace DiffWalk.Cat
open Pruned
abbrev Colour := Nat → Nat → Prop
def Duplicates (n : Nat) (A : Colour) (j h : Nat) : Prop :=
  ∃ e f, e ≠ f ∧ A j e ∧ A j f ∧
     (own n e).testBit h = true ∧ (own n f).testBit h = true
structure Source (n : Nat) (A : Colour) : Prop where
  column : ∀ h, h < 6 → ∀ i, i < 7 → col n h i < 7
  symbol : ∀ h, h < 6 → ∀ i, i < 7 → rank n h i < 7
  reach : ∀ j, j < 6 → ∀ h, h < 6 → h ≠ j → ∃ i, i < 7 ∧ A j (loc n h i)
  omits : ∀ j, j < 6 → ∀ e, A j e → (own n e).testBit j = false
  distinct : ∀ j k e, j < 6 → k < 6 → A j e → A k e → j = k
  disjoint : ∀ j, j < 6 → ∀ h i k l, h < 6 → i < 7 → k < 6 → l < 7 →
    A j (loc n h i) → A j (loc n k l) → loc n h i ≠ loc n k l →
    axes n h i &&& axes n k l = 0
  apart : ∀ j, j < 6 → ∀ h k, Duplicates n A j h → Duplicates n A j k → h = k
  repeated : ∀ e, e < 49 → ∀ h k, h ≠ k →
    (own n e).testBit h = true → (own n e).testBit k = true → ∃ j, j < 6 ∧ A j e
def Has (n x h : Nat) := ∃ e, x.testBit (7*e) = true ∧ (own n e).testBit h = true
def Exact (A : Colour) (j x : Nat) :=
  ∀ i, x.testBit i = true → ∃ e, i = 7*e ∧ A j e
structure Choice (n : Nat) (A : Colour) (j x : Nat) : Prop where
  support : Exact A j x
  covers : ∀ h, h < 6 → h ≠ j → Has n x h
structure State (n : Nat) (A : Colour) (j h busy seen rep x : Nat) : Prop where
  processed : ∀ k, k < h → seen.testBit k = true
  history : ∀ k, seen.testBit k = true ↔ k = j ∨ Has n x k
  support : Exact A j x
  free : ∀ k i, k < 6 → i < 7 → seen.testBit k = false →
    A j (loc n k i) → busy &&& axes n k i = 0
  twice : ∀ k, rep.testBit k = true → Duplicates n A j k
variable {A : Colour} {n j h busy seen rep x : Nat}
theorem Source.member (a : Source n A) (hh : h < 6) {i : Nat} (hi : i < 7) :
    (own n (loc n h i)).testBit h = true := by
  rw [bitOwn]
  have b := a.column h hh i hi
  have d : loc n h i / 7 = i := by unfold loc; omega
  rw [d]
  exact ⟨hh,by unfold loc; omega⟩
theorem Exact.at (s : Exact A j x) {e : Nat} (he : x.testBit (7*e) = true) : A j e := by
  obtain ⟨t,eq,ht⟩ := s _ he
  rwa [show e = t by omega]
theorem Choice.retains (a : Source n A) (hj : j < 6) (c : Choice n A j x)
    {e k : Nat} (he : A j e) (ne : h ≠ k) (u : (own n e).testBit h = true)
    (v : (own n e).testBit k = true) : x.testBit (7*e) = true := by
  cases q : x.testBit (7*e) with
  | true => rfl
  | false =>
    have twice (l) (hl : (own n e).testBit l = true) : Duplicates n A j l := by
      have nlj : l ≠ j := by
        rintro rfl
        rw [a.omits _ hj _ he] at hl
        contradiction
      obtain ⟨f,hf,of'⟩ := c.covers l ((bitOwn _ _ _).mp hl).1 nlj
      refine ⟨e,f,?_,he,c.support.at hf,hl,of'⟩
      rintro rfl
      rw [q] at hf
      contradiction
    exact (ne (a.apart j hj h k (twice _ u) (twice _ v))).elim
theorem start (n : Nat) (A : Colour) (j : Nat) :
    State n A j 0 0 (flag j) 0 0 := by
  refine ⟨fun k hk => (Nat.not_lt_zero _ hk).elim,?_,?_,?_,?_⟩
  · intro k
    rw [bitFlag]
    simp [Has]
    exact eq_comm
  · simp [Exact]
  · simp
  simp
theorem State.skip (s : State n A j h busy seen rep x) (e : seen.testBit h = true) :
    State n A j (h+1) busy seen rep x := by
  refine {s with processed := ?_}
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with q|q
  · exact s.processed k q
  exact q.symm ▸ e
theorem State.fresh (s : State n A j h busy seen rep x) (a : Source n A)
    (hh : h < 6) (unseen : seen.testBit h = false) {i : Nat} (hi : i < 7) :
    x.testBit (7 * loc n h i) = false := by
  cases q : x.testBit (7 * loc n h i) with
  | false => rfl
  | true =>
    have p := (s.history h).mpr (.inr ⟨_,q,a.member hh hi⟩)
    rw [unseen] at p
    contradiction
theorem State.repeat (s : State n A j h busy seen rep x) (a : Source n A)
    (hj : j < 6) (hh : h < 6) (unseen : seen.testBit h = false)
    {i : Nat} (hi : i < 7) (coloured : A j (loc n h i)) :
    ∀ k, (rep ||| (seen &&& own n (loc n h i))).testBit k = true → Duplicates n A j k := by
  intro k w
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at w
  rcases w with v|⟨b,o⟩
  · exact s.twice _ v
  rcases (s.history k).mp b with rfl|⟨e,use,p⟩
  · rw [a.omits _ hj _ coloured] at o
    contradiction
  refine ⟨e,_,?_,s.support.at use,coloured,p,o⟩
  rintro rfl
  rw [s.fresh a hh unseen hi] at use
  contradiction
theorem State.add (s : State n A j h busy seen rep x) (a : Source n A)
    (hj : j < 6) (hh : h < 6) (unseen : seen.testBit h = false)
    {i : Nat} (hi : i < 7) (coloured : A j (loc n h i)) :
    State n A j (h+1) (busy ||| axes n h i) (seen ||| own n (loc n h i))
      (rep ||| (seen &&& own n (loc n h i))) (x ||| flag (7*loc n h i)) := by
  refine ⟨?_,?_,?_,?_,s.repeat a hj hh unseen hi coloured⟩
  · intro k hk
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with q|rfl
    · exact .inl (s.processed _ q)
    exact .inr (a.member hh hi)
  · intro k
    rw [Nat.testBit_or,Bool.or_eq_true,s.history]
    constructor
    · rintro ((hkj|⟨e,b,p⟩)|o)
      · exact .inl hkj
      · exact .inr ⟨e,by simp [b],p⟩
      exact .inr ⟨_,by simp [Bool.or_eq_true,bitFlag],o⟩
    rintro (hkj|⟨e,b,p⟩)
    · exact .inl (.inl hkj)
    rw [Nat.testBit_or,Bool.or_eq_true,bitFlag] at b
    rcases b with f|f
    · exact .inl (.inr ⟨e,f,p⟩)
    exact .inr (by rwa [show loc n h i = e by omega])
  · intro k hk
    rw [Nat.testBit_or,Bool.or_eq_true,bitFlag] at hk
    exact hk.elim (s.support k) (fun e => ⟨_,e.symm,coloured⟩)
  intro k l hk hl missing c
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at missing
  have ne : loc n h i ≠ loc n k l := by
    intro e
    have q := missing.2
    rw [e,a.member hk hl] at q
    contradiction
  rw [Nat.and_or_distrib_right,s.free _ _ hk hl missing.1 c,
    a.disjoint j hj h i k l hh hi hk hl coloured c ne]
  rfl
end DiffWalk.Cat

namespace DiffWalk.Cat.Fast
open Pruned
theorem rows_mem {f : Nat → Bool} (ok : rows f = true) (i : Nat) (h : i < 7) : f i = true := by
  simp only [rows,Bool.and_eq_true] at ok
  have a : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
theorem flag_eq (x i : Nat) : Nat.beq (Nat.land x (flag i)) 0 = !x.testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.beq_eq,Bool.not_eq_true']
  exact andFlag x i
variable {A : Colour} {n j : Nat}
theorem exists_choice (a : Source n A) (hj : j < 6)
    {xs : List Nat} {k busy seen rep x : Nat} (hk : k ≤ 6)
    (s : State n A j (6-k) busy seen rep x)
    (ok : visit n j xs k busy seen rep x = true) :
    ∃ y ∈ xs, Choice n A j y := by
  induction k generalizing busy seen rep x with
  | zero =>
    rw [visit,List.contains_iff_mem] at ok
    refine ⟨x,ok,s.support,?_⟩
    intro h hh ne
    exact ((s.history h).mp (s.processed h hh)).resolve_left ne
  | succ k ih =>
    let h := 5-k
    have hh : h < 6 := by unfold h; omega
    have pred : 6-(k+1) = h := by unfold h; omega
    have next : 6-k = h+1 := by unfold h; omega
    rw [pred] at s
    rw [visit] at ok
    dsimp only at ok
    rw [flag_eq] at ok
    cases q : seen.testBit h with
    | true =>
      rw [show seen.testBit (5-k) = true from q] at ok
      have sc := s.skip q
      rw [← next] at sc
      exact ih (by omega) sc ok
    | false =>
      rw [show seen.testBit (5-k) = false from q] at ok
      have ne : h ≠ j := by
        intro eq
        have yes := (s.history h).mpr (.inl eq)
        rw [q] at yes
        contradiction
      obtain ⟨i,hi,coloured⟩ := a.reach j hj h hh ne
      rw [Bool.not_false,cond_true] at ok
      have row := rows_mem ok i hi
      have free : Nat.beq (Nat.land busy (axes n (5-k) i)) 0 = true := by
        rw [Nat.beq_eq]
        exact s.free _ _ hh hi q coloured
      rw [free,cond_true,flag_eq,a.omits j hj _ coloured,Bool.not_false,cond_true] at row
      have one : Nat.beq (Nat.land
          (Nat.lor rep (Nat.land seen (own n (loc n (5-k) i))))
          (Nat.sub (Nat.lor rep (Nat.land seen (own n (loc n (5-k) i)))) 1)) 0 = true := by
        simp only [Nat.beq_eq,Nat.land_eq,Nat.lor_eq,Nat.sub_eq]
        apply eq_of_beq
        apply single_of_unique
        intro u v hu hv
        exact a.apart j hj u v (s.repeat a hj hh q hi coloured u hu)
          (s.repeat a hj hh q hi coloured v hv)
      rw [one,cond_true] at row
      have sc := s.add a hj hh q hi coloured
      rw [← next] at sc
      exact ih (by omega) sc row
theorem menu_choice (a : Source n A) (hj : j < 6)
    {xs : List Nat} (ok : visit n j xs 6 0 (flag j) 0 0 = true) :
    ∃ y ∈ xs, Choice n A j y :=
  exists_choice a hj (Nat.le_refl _) (start _ _ _) ok
end DiffWalk.Cat.Fast

namespace DiffWalk.Cat
open Pruned
variable {A : Colour} {n b m j x e : Nat}
theorem bitCode (z e i : Nat) :
    (code z e).testBit i = true ↔ i < 7 ∧ z.testBit (7*e+i) = true := by
  change (((z >>> (7*e)) % 2^7).testBit i = true) ↔ _
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq]
theorem Exact.digit (s : Exact A j x) (e : Nat) :
    code x e = if x.testBit (7*e) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [bitCode]
  cases h : x.testBit (7*e)
  · simp only [Bool.false_eq_true,if_false,Nat.zero_testBit,iff_false]
    rintro ⟨hi,t⟩
    obtain ⟨_,eq,_⟩ := s _ t
    have : i = 0 := by omega
    rw [this,Nat.add_zero,h] at t
    contradiction
  simp only [if_true,Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨hi,t⟩
    obtain ⟨_,eq,_⟩ := s _ t
    omega
  rintro rfl
  exact ⟨by decide,h⟩
theorem Exact.scale (s : Exact A j x) (d : Nat) (hd : d < 128) (e : Nat) :
    code (x*d) e = if x.testBit (7*e) then d else 0 := by
  have aligned (k) : (x*d) >>> (7*k) = (x >>> (7*k))*d := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Nat.shiftRight_add,Nat.shiftRight_add x,ih]
      have noCarry : (x >>> (7*k)) % 128 * d < 128 := by
        change code x k * d < 128
        rw [s.digit]
        split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega
      let y := x >>> (7*k)
      have write : y*d = 128*(y/128*d)+(y%128)*d := by
        rw [← Nat.mul_assoc,← Nat.add_mul,Nat.div_add_mod]
      change (y*d) >>> 7 = (y >>> 7)*d
      rw [write,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
        show (2:Nat)^7 = 128 by decide,Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt noCarry,Nat.add_zero]
  rw [code,aligned,← Nat.mod_mul_mod]
  change (code x e * d) % 128 = _
  rw [s.digit]
  split <;> simp [Nat.mod_eq_of_lt hd]
theorem changeCode (s : Exact A j x) {d : Nat} (hd : d < 128) (u e : Nat) :
    code (u ^^^ (x*d)) e = code u e ^^^ (if x.testBit (7*e) then d else 0) := by
  have t : code (u ^^^ (x*d)) e = code u e ^^^ code (x*d) e := by
    change ((u ^^^ (x*d)) >>> (7*e)) % 2^7 =
      (u >>> (7*e)) % 2^7 ^^^ ((x*d) >>> (7*e)) % 2^7
    rw [Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]
  rw [t,s.scale d hd]
theorem toggle (hj : j < 6) {a : Nat} (ha : a < 128) (q : a / 8 % 8 = 7) :
    let z := a ^^^ (8*(7-j))
    z%8 = a%8 ∧ z/8%8 = j ∧ z/64 = a/64 := by
  have t : ∀ i : Fin 6, ∀ a : Fin 128, a.val/8%8 = 7 →
      let z := a.val ^^^ (8*(7-i.val))
      z%8 = a.val%8 ∧ z/8%8 = i.val ∧ z/64 = a.val/64 := by decide +kernel
  exact t ⟨j,hj⟩ ⟨a,ha⟩ q
theorem specPrimary (ok : primary n b e = true) (ht : tag b e < 7) :
    target b e = 7 ∧
    (∃ h, h < 6 ∧ col n h (e/7) = e%7 ∧ rank n h (e/7) = tag b e) ∧
    (unique b e = 1 → ∀ i k, i < 7 → k < 7 →
       rank n 0 i = tag b e → rank n 0 k = tag b e → i = k) := by
  simp only [primary,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
  obtain ⟨⟨t,w⟩,u⟩ := ok.resolve_left (Nat.ne_of_lt ht)
  obtain ⟨h,hh,hit⟩ := ofSome w
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hit
  refine ⟨t,⟨h,hh,hit⟩,?_⟩
  intro eq i k hi hk a b'
  exact flags_single (u.resolve_left (fun q => q eq)) hi hk (beq_iff_eq.mpr a) (beq_iff_eq.mpr b')
def Compulsory (n m : Nat) : Prop :=
  ∀ i, m.testBit i = true → ∃ e, e < 49 ∧ i = 7*e ∧ ∃ h k, h ≠ k ∧
    (own n e).testBit h = true ∧ (own n e).testBit k = true
theorem specMandatory (bound : m >>> 343 = 0)
    (rows : ∀ e, e < 49 → mandatory n m e = true) : Compulsory n m := by
  intro i bit
  have li : i < 343 := by
    apply Nat.lt_of_not_ge
    intro g
    have a := congrArg (fun u : Nat => u.testBit (i-343)) bound
    simp only [Nat.testBit_shiftRight,Nat.add_sub_of_le g,bit,Nat.zero_testBit] at a
    contradiction
  let e := i/7
  have le : e < 49 := by unfold e; omega
  have eq : i = 7*e + i%7 := by unfold e; omega
  have c := (bitCode m e (i%7)).mpr ⟨by omega,by rwa [←eq]⟩
  have v := rows _ le
  simp only [mandatory,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at v
  rcases v with zero|⟨one,f⟩
  · rw [zero,Nat.zero_testBit] at c
    contradiction
  rw [one,Nat.testBit_one_eq_true_iff_self_eq_zero] at c
  refine ⟨e,le,by omega,?_⟩
  apply Classical.byContradiction
  intro no
  have r : single (own n e) = true := by
    apply single_of_unique
    intro h k a b
    exact Classical.byContradiction fun ne => no ⟨h,k,ne,a,b⟩
  rw [f] at r
  contradiction
end DiffWalk.Cat

namespace DiffWalk.Cat
open Pruned
def Shared (n e : Nat) := ∃ h k, h ≠ k ∧
   (own n e).testBit h = true ∧ (own n e).testBit k = true
def Realises (n : Nat) (A : Colour) (m : Nat) : Prop :=
  ∀ e, e < 49 → tag m e < 7 →
    (∃ h, h < 6 ∧ col n h (e/7) = e%7 ∧ rank n h (e/7) = tag m e) ∧
    (unique m e = 1 → ∀ i k, i < 7 → k < 7 →
        rank n 0 i = tag m e → rank n 0 k = tag m e → i = k) ∧
    (target m e < 6 → A (target m e) e)
structure Frontier (n : Nat) (A : Colour) (m used seen : Nat) : Prop where
  placed : Realises n A m
  unused : ∀ e, e < 49 → tag m e < 7 → seen.testBit (7*e) = false → target m e = 7
  marked : ∀ i, seen.testBit i = true → ∃ e j, i = 7*e ∧ j < 6 ∧ used.testBit j = true ∧ A j e
  covered : ∀ e, Shared n e → ∀ j, j < 6 → used.testBit j = true → A j e → seen.testBit (7*e) = true
variable {n m j x used seen must : Nat} {A : Colour}
theorem freshBoard (A : Colour) (ok : ∀ e, e < 49 → primary n m e = true) :
    Frontier n A m 0 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e he ht
    obtain ⟨t,h,u⟩ := specPrimary (ok e he) ht
    exact ⟨h,u,fun a => by omega⟩
  · intro e he ht _
    exact (specPrimary (ok e he) ht).1
  · simp
  simp
theorem Frontier.apart (f : Frontier n A m used seen) (a : Source n A)
    (hj : j < 6) (z : used.testBit j = false) (c : Choice n A j x) : seen &&& x = 0 := by
  apply disjoint.mpr
  intro i b p
  obtain ⟨e,k,rfl,hk,u,mk⟩ := f.marked _ b
  have eq := a.distinct k j e hk hj mk (c.support.at p)
  rw [eq,z] at u
  contradiction
theorem Frontier.finish (f : Frontier n A m used seen) (a : Source n A)
    (r : Compulsory n must) (all : used = 63) : seen &&& must = must := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases b : must.testBit i with
  | false => simp
  | true =>
    obtain ⟨e,he,rfl,h,k,ne,p,q⟩ := r _ b
    obtain ⟨j,hj,c⟩ := a.repeated e he h k ne p q
    have t : used.testBit j = true := by
      rw [all,show 63 = (2:Nat)^6 - 1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact hj
    rw [f.covered _ ⟨h,k,ne,p,q⟩ _ hj t c]
    rfl
theorem ProjectionDigit (hj : j < 6) {p : Nat} (hp : p < 128) :
    (p ^^^ (8*(7-j)))%8 = p%8 := by
  have t : ∀ i : Fin 6, ∀ a : Fin 128,
      (a.val ^^^ (8*(7-i.val)))%8 = a.val%8 := by decide +kernel
  exact t ⟨j,hj⟩ ⟨p,hp⟩
theorem Frontier.extend (f : Frontier n A m used seen) (a : Source n A) (hj : j < 6)
    (c : Choice n A j x) (dis : seen &&& x = 0) :
    Frontier n A (m ^^^ x*(8*(7-j))) (used ||| flag j) (seen ||| x) := by
  let m' := m ^^^ x*(8*(7-j))
  have digit (e : Nat) : code m' e =
      code m e ^^^ (if x.testBit (7*e) then 8*(7-j) else 0) :=
    changeCode c.support (by omega) m e
  have preserve (e : Nat) : tag m' e = tag m e := by
    unfold tag
    rw [digit]
    split
    · exact ProjectionDigit hj (Nat.mod_lt _ (by decide))
    simp
  refine ⟨?_,?_,?_,?_⟩
  · intro e he ht
    change tag m' e < 7 at ht
    rw [preserve] at ht
    obtain ⟨w,u,t⟩ := f.placed e he ht
    change (∃ h, h < 6 ∧ col n h (e/7) = e%7 ∧ rank n h (e/7) = tag m' e) ∧
      (unique m' e = 1 → ∀ i k, i < 7 → k < 7 →
        rank n 0 i = tag m' e → rank n 0 k = tag m' e → i = k) ∧
      (target m' e < 6 → A (target m' e) e)
    rw [preserve]
    refine ⟨w,?_⟩
    cases b : x.testBit (7*e) with
    | false =>
      have eq : code m' e = code m e := by simp [digit,b]
      unfold unique target
      rw [eq]
      exact ⟨u,t⟩
    | true =>
      have p : seen.testBit (7*e) = false := by
        cases h : seen.testBit (7*e)
        · rfl
        exact (disjoint.mp dis _ h b).elim
      obtain ⟨_,tv,sv⟩ := toggle hj (show code m e < 128 from Nat.mod_lt _ (by decide))
        (f.unused e he ht p)
      unfold unique target
      rw [digit,if_pos b,tv,sv]
      exact ⟨u,fun _ => c.support.at b⟩
  · intro e he ht free
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at free
    change tag m' e < 7 at ht
    rw [preserve] at ht
    change target m' e = 7
    have eq : code m' e = code m e := by simp [digit,free.2]
    rw [target,eq]
    exact f.unused e he ht free.1
  · intro i hi
    rw [Nat.testBit_or,Bool.or_eq_true] at hi
    rcases hi with b|b
    · obtain ⟨e,k,eq,hk,u,v⟩ := f.marked _ b
      exact ⟨e,k,eq,hk,by simp [u],v⟩
    obtain ⟨e,eq,p⟩ := c.support _ b
    exact ⟨e,j,eq,hj,by simp [Bool.or_eq_true,bitFlag],p⟩
  intro e sh k hk u p
  rw [Nat.testBit_or,Bool.or_eq_true,bitFlag] at u
  rw [Nat.testBit_or,Bool.or_eq_true]
  rcases u with b|rfl
  · exact .inl (f.covered _ sh _ hk b p)
  obtain ⟨h,l,ne,v,w⟩ := sh
  exact .inr (Choice.retains a hj c p ne v w)
namespace Fast
theorem combine_classes (a : Source n A) (r : Compulsory n must) {gs : List Menu}
    (f : Frontier n A m used seen) (ok : menus n must gs used = true) :
    ∃ t, Realises n A t ∧ available must t gs seen m := by
  induction gs generalizing used seen m with
  | nil =>
    simp only [menus,Bool.or_eq_true,beq_iff_eq] at ok
    refine ⟨m,f.placed,?_⟩
    rw [available]
    refine ⟨?_,rfl⟩
    rcases ok with z|all
    · simp [z]
    exact f.finish a r all
  | cons p gs ih =>
    obtain ⟨d,xs⟩ := p
    simp only [menus,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hj,eq⟩,fresh⟩,pass⟩,tail⟩ := ok
    obtain ⟨x,mem,c⟩ := menu_choice a hj pass
    have dis := f.apart a hj ((andFlag _ _).mp fresh) c
    have fresh' := f.extend a hj c dis
    have checked := tail.resolve_left (fun e => by
      have z := List.isEmpty_iff.mp e
      rw [z] at mem
      contradiction)
    obtain ⟨t,b,v⟩ := ih fresh' checked
    refine ⟨t,b,?_⟩
    rw [available]
    exact ⟨x,mem,dis,by rw [eq]; exact v⟩
theorem cover (a : Source n A) {b : Batch} (ok : valid n b = true) :
    ∃ m, Realises n A m ∧ available b.2.1 m b.2.2 0 b.1 := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨pass,bound⟩,h⟩ := ok
  have good (e) (he : e < 49) : primary n b.1 e = true ∧ mandatory n b.2.1 e = true := by
    rw [← Bool.and_eq_true]
    exact ofEvery h e he
  have r := specMandatory (eq_of_beq bound) (n:=n) (fun e he => (good e he).2)
  have f := freshBoard A (n:=n) (fun e he => (good e he).1)
  exact combine_classes a r f pass
theorem zip_mem {L : List Nat} {D : List Batch} (checked : zip L D = true) (mem : n ∈ L) :
    ∃ b ∈ D, valid n b = true := by
  induction L generalizing D with
  | nil => contradiction
  | cons x xs ih =>
    cases D with
    | nil => contradiction
    | cons b bs =>
      rw [zip,Bool.and_eq_true] at checked
      rcases List.mem_cons.mp mem with rfl|h
      · exact ⟨b,List.mem_cons_self,checked.1⟩
      obtain ⟨c,m,hc⟩ := ih checked.2 h
      exact ⟨c,List.mem_cons_of_mem _ m,hc⟩
theorem contradiction_of_mem (a : Source n A)
    {V : Type} {arith : Arithmetic V}
    (semantics : ∀ m, Realises n A m → Nonempty (Labelling m arith))
    {L : List Nat} {D : List Batch} (checked : zip L D = true) (closed : Closed D)
    (mem : n ∈ L) : False := by
  obtain ⟨b,hb,ok⟩ := zip_mem checked mem
  obtain ⟨m,r,s⟩ := cover a ok
  obtain ⟨lab⟩ := semantics m r
  exact closed b hb lab s
end Fast
end DiffWalk.Cat

namespace DiffWalk.Orbit
inductive Tree where
| leaf (xs : List Nat)
| fork (a b : Tree)
def Tree.items : Tree → List Nat
| .leaf l => l
| .fork a b => a.items ++ b.items
def Tree.lookup : Tree → Nat → Option Nat
| .leaf l, n => l[n]?
| .fork a b, n => if n % 2 = 0 then a.lookup (n/2) else b.lookup (n/2)
theorem Tree.found {t : Tree} {k x : Nat} (h : t.lookup k = some x) : x ∈ t.items := by
  induction t generalizing k with
  | leaf l => exact List.mem_of_getElem? h
  | fork a b i j =>
    rw [Tree.items, List.mem_append]
    rw [lookup] at h
    split at h
    · exact .inl (i h)
    · exact .inr (j h)
def num (f i : Nat) := (f >>> (3*i)) % 8
def atCell (n h i : Nat) := (n >>> (6*(7*h+i))) % 64
def every (p : Nat → Bool) : Nat → Bool
| 0 => true
| n+1 => p n && every p n
theorem all_of {p : Nat → Bool} {n : Nat} (h : every p n = true) (i : Nat) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e ▸ h.1
    exact ih h.2 (by omega)
def perm (n f inv : Nat) := every (fun i => decide (num f i < n) && num inv (num f i) == i) n
theorem good {n f inv : Nat} (h : perm n f inv = true) :
    ∃ a : Fin n → Fin n, (∀ i j, a i = a j → i = j) ∧ (∀ i, (a i).val = num f i.val) := by
  have ok (i : Fin n) : num f i.val < n ∧ num inv (num f i.val) = i.val := by
    have e := all_of h i.val i.isLt
    simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using e
  refine ⟨fun i => ⟨num f i.val,(ok i).1⟩,?_,fun i => rfl⟩
  intro i j e
  have z : num f i.val = num f j.val := congrArg Fin.val e
  exact Fin.ext ((ok i).2.symm.trans ((congrArg (num inv) z).trans (ok j).2))
def test (a b g r c t : Nat) :=
  every (fun h => every (fun i =>
    let v := atCell a h i
    atCell b (num g h) (num r i) == num c (v%8) + 8*num t (v/8)) 7) 6
def verify (a b w : Nat) :=
  if a == b then true else
  perm 6 w (w >>> 81) && perm 7 (w >>> 18) (w >>> 99) &&
  perm 7 (w >>> 39) (w >>> 120) && perm 7 (w >>> 60) (w >>> 141) &&
  test a b w (w >>> 18) (w >>> 39) (w >>> 60)
def Same (a b : Nat) : Prop :=
  ∃ (g : Fin 6 → Fin 6) (r c t : Fin 7 → Fin 7),
    (∀ i j, g i = g j → i = j) ∧ (∀ i j, r i = r j → i = j) ∧
    (∀ i j, c i = c j → i = j) ∧ (∀ i j, t i = t j → i = j) ∧
    ∀ (h : Fin 6) (i j u : Fin 7), atCell a h.val i.val = j.val + 8*u.val →
       atCell b (g h).val (r i).val = (c j).val + 8*(t u).val
theorem valid {a b w : Nat} (h : verify a b w = true) : Same a b := by
  unfold verify at h
  split at h
  · rename_i e
    have : a = b := by simpa using e
    subst b
    exact ⟨id,id,id,id,fun _ _ x => x,fun _ _ x => x,fun _ _ x => x,fun _ _ x => x,fun _ _ _ _ x => x⟩
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hg,hr⟩,hc⟩,ht⟩,hh⟩ := h
  obtain ⟨g,ig,eg⟩ := good hg
  obtain ⟨r,ir,er⟩ := good hr
  obtain ⟨c,ic,ec⟩ := good hc
  obtain ⟨t,it,et⟩ := good ht
  refine ⟨g,r,c,t,ig,ir,ic,it,?_⟩
  intro k i j u e
  rw [eg,er,ec,et]
  have q := all_of (all_of hh k.val k.isLt) i.val i.isLt
  have z := beq_iff_eq.mp q
  have ej : atCell a k.val i.val % 8 = j.val := by omega
  have eu : atCell a k.val i.val / 8 = u.val := by omega
  rw [ej,eu] at z
  exact z
def check (d : Tree) : List Nat → List Nat → Bool
| [], [] => true
| a::l, w::ws => match d.lookup (w >>> 162) with
   | some b => verify a b w && check d l ws
   | none => false
| _, _ => false
def Covers (C L : List Nat) := ∀ a ∈ L, ∃ b ∈ C, Same a b
theorem sound {d : Tree} {L W : List Nat} (ok : check d L W = true) : Covers d.items L := by
  induction L generalizing W with
  | nil => intro a ha; contradiction
  | cons x l ih =>
    cases W with
    | nil => contradiction
    | cons w ws =>
      rw [check] at ok
      cases e : d.lookup (w >>> 162) with
      | none => simp [e] at ok
      | some b =>
        simp only [e,Bool.and_eq_true] at ok
        intro a ha
        rcases List.mem_cons.mp ha with rfl|m
        · exact ⟨b,Tree.found e,valid ok.1⟩
        exact ih ok.2 a m
theorem join {C L R : List Nat} (a : Covers C L) (b : Covers C R) : Covers C (L ++ R) := by
  intro x h
  exact (List.mem_append.mp h).elim (a x) (b x)
theorem joinGroups {C : List Nat} {L : List (List Nat)} {R : List Nat}
    (a : Covers C R) (b : Covers C L.flatten) : Covers C (R :: L).flatten := join a b
end DiffWalk.Orbit

namespace J.Cut.Projected
open Finset Function Projection Marked
open scoped Classical
def tags (tag : I → I) (X Y : Seq) :=
  ∀ i j, tag i = tag j ↔ X i + Y i = X j + Y j
def merge (a b : I) : I → I := fun i => if i = b then a else i
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ}
theorem labels (m : Match P S X Y Z W c) :
    tags id X Y ∨ ∃ a b, a < b ∧ tags (merge a b) X Y := by
  let u := fun i => X i + Y i
  by_cases ok : Injective u
  · exact .inl fun _ _ => ok.eq_iff.symm
  right
  obtain ⟨i,j,ne,e⟩ := Exchange.collision_iff.mpr ok
  have orient : ∃ a b, a < b ∧ u a = u b :=
    (lt_or_gt_of_ne ne).elim (fun h => ⟨i,j,h,e⟩) (fun h => ⟨j,i,h,e.symm⟩)
  obtain ⟨a,b,ab,tie⟩ := orient
  let s := univ.erase b
  have mem (i) : merge a b i ∈ s := by
    by_cases h : i = b
    · simp [merge,s,h,ab.ne]
    simp [merge,s,h]
  have same (i) : u (merge a b i) = u i := by
    by_cases h : i = b
    · rw [merge,if_pos h,h]; exact tie
    simp [merge,h]
  have sub : univ.image u ⊆ s.image u := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_,mem i,same i⟩
  have sz : s.card = 6 := by
    rw [show s = univ.erase b from rfl,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have inj := card_image_iff.mp (le_antisymm (card_image_le (s := s) (f := u))
    (sz.le.trans (m.sz.trans (card_le_card sub))))
  refine ⟨a,b,ab,fun i j => ?_⟩
  change merge a b i = merge a b j ↔ u i = u j
  exact ⟨fun e => (same i).symm.trans ((congrArg u e).trans (same j)),
    fun e => inj (mem i) (mem j) ((same i).trans (e.trans (same j).symm))⟩
abbrev Point := I × I
def atRow (P : Fam) (h : H) (i : I) : Point := (i,P h i)
def chosen (P : Fam) (r : Picks) (j : H) :=
  (univ.erase j).image fun h => atRow P h (r h j)
def many (P : Fam) (r : Picks) (j h : H) :=
  ∃ i l, i ≠ l ∧ atRow P h i ∈ chosen P r j ∧ atRow P h l ∈ chosen P r j
structure Cover (P S : Fam) (tag : I → I) (r : Picks) : Prop where
  constant : ∀ h k i, P h i = P k i → tag (S h i) = tag (S k i)
  hit : ∀ h j, (∃ i, atRow P h i ∈ chosen P r j) ↔ j ≠ h
  different : ∀ i j, i ≠ j → Disjoint (chosen P r i) (chosen P r j)
  required : ∀ h k i, h ≠ k → P h i = P k i → ∃ j, atRow P h i ∈ chosen P r j
  row : ∀ j, Set.InjOn (fun p : Point => p.1) ↑(chosen P r j)
  col : ∀ j, Set.InjOn (fun p : Point => p.2) ↑(chosen P r j)
  sym : ∀ j h k i l, atRow P h i ∈ chosen P r j → atRow P k l ∈ chosen P r j →
    tag (S h i) = tag (S k l) → i = l
  single : ∀ j h k, many P r j h → many P r j k → h = k
set_option maxHeartbeats 800000 in
theorem coverage (m : Match P S X Y Z W c) {tag : I → I} (t : tags tag X Y)
    {r : Picks} (pl : placement P S r)
    (fit : ∀ h j, j ≠ h → Z (r h j) + Y (P h (r h j)) = c j) :
    Cover P S tag r := by
  have val (j) (p : Point) (hp : p ∈ chosen P r j) : Z p.1 + Y p.2 = c j := by
    obtain ⟨h,hj,rfl⟩ := mem_image.mp hp
    exact fit h j (Ne.symm (mem_erase.mp hj).1)
  have occurs (h j) (ne : j ≠ h) : atRow P h (r h j) ∈ chosen P r j :=
    mem_image.mpr ⟨h,mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩,rfl⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h k i e
    rw [t _ _,← m.add h i,← m.add k i,e]
  · intro h j
    constructor
    · rintro ⟨i,hi⟩
      exact (m.cover h j).mp ⟨i,val _ _ hi⟩
    exact fun ne => ⟨_,occurs _ _ ne⟩
  · intro i j ne
    exact disjoint_left.mpr fun p hp hq => ne (m.ci ((val _ p hp).symm.trans (val _ p hq)))
  · intro h k i ne same
    rcases pl.2.2.2.1 h k i ne same with ⟨j,n,e⟩|⟨j,n,e⟩
    · exact ⟨j,e ▸ occurs _ _ n⟩
    have z : atRow P h i = atRow P k (r k j) := by simp [atRow,e,same]
    exact ⟨j,z.symm ▸ occurs _ _ n⟩
  · intro j a ha b hb eq
    have e := (val _ _ ha).trans (val _ _ hb).symm
    change a.1 = b.1 at eq
    rw [eq] at e
    exact Prod.ext eq (m.yi (add_left_cancel e))
  · intro j a ha b hb eq
    have e := (val _ _ ha).trans (val _ _ hb).symm
    change a.2 = b.2 at eq
    rw [eq] at e
    exact Prod.ext (m.zi (add_right_cancel e)) eq
  · intro j h k i l hi hl e
    have w := (t _ _).mp e
    rw [← m.add h i,← m.add k l] at w
    have u : Z i + Y (P h i) = Z l + Y (P k l) := (val _ _ hi).trans (val _ _ hl).symm
    apply m.diff
    dsimp only
    linarith only [u,w]
  rintro j h k ⟨a,b,ab,ha,hb⟩ ⟨d,e,de,hd,he⟩
  by_contra ne
  have g := (val j _ ha).symm
  exact m.apart h k ne a (.inr ⟨a,b,ab,rfl,(val j _ hb).trans g⟩)
    ⟨d,(val j _ hd).trans g⟩ (.inr ⟨d,e,de,(val j _ hd).trans g,(val j _ he).trans g⟩)
theorem produces (m : Match P S X Y Z W c) {tag : I → I} (t : tags tag X Y) :
    ∃ r, Cover P S tag r ∧
      ∀ j, ∀ p ∈ chosen P r j, Z p.1 + Y p.2 = c j := by
  obtain ⟨r,diag,inj,fit⟩ := choose_marks m
  refine ⟨r,coverage m t (placements m r diag inj fit) fit,?_⟩
  intro j p hp
  obtain ⟨h,hj,rfl⟩ := mem_image.mp hp
  exact fit h j (Ne.symm (mem_erase.mp hj).1)
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection Marked
open scoped Classical
abbrev Block := Finset Point
def touches (P : Fam) (A : Block) (h : H) :=
  ∃ i, atRow P h i ∈ A
def twice (P : Fam) (A : Block) (h : H) :=
  ∃ i k, i ≠ k ∧ atRow P h i ∈ A ∧ atRow P h k ∈ A
structure Guard (P S : Fam) (tag : I → I) (j : H) (A : Block) : Prop where
  miss : ¬touches P A j
  rows : Set.InjOn (fun p : Point => p.1) ↑A
  columns : Set.InjOn (fun p : Point => p.2) ↑A
  primary : ∀ h k i l, atRow P h i ∈ A → atRow P k l ∈ A →
    tag (S h i) = tag (S k l) → i = l
  single : ∀ h k, twice P A h → twice P A k → h = k
def firstMissing (P : Fam) (j : H) (A : Block) (h : H) :=
  h ≠ j ∧ ¬touches P A h ∧ ∀ k, k < h → k ≠ j → touches P A k
inductive Route (P S : Fam) (tag : I → I) (j : H) : Block → Prop
  | start : Route P S tag j ∅
  | step {A : Block} (h : H) (i : I) (before : Route P S tag j A)
      (least : firstMissing P j A h) (ok : Guard P S tag j (insert (atRow P h i) A)) :
      Route P S tag j (insert (atRow P h i) A)
variable {P S : Fam} {tag : I → I} {r : Picks} {j : H} {A : Block}
theorem Cover.guard (a : Cover P S tag r) (sub : A ⊆ chosen P r j) :
    Guard P S tag j A := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨i,hi⟩
    exact (a.hit j j).mp ⟨i,sub hi⟩ rfl
  · exact fun _ hx _ hy => a.row j (sub hx) (sub hy)
  · exact fun _ hx _ hy => a.col j (sub hx) (sub hy)
  · exact fun h k i l hi hl => a.sym j h k i l (sub hi) (sub hl)
  rintro h k ⟨i,l,il,hi,hl⟩ ⟨b,c,bc,hb,hc⟩
  exact a.single j h k ⟨i,l,il,sub hi,sub hl⟩ ⟨b,c,bc,sub hb,sub hc⟩
theorem Cover.route (a : Cover P S tag r) (j : H) :
    ∃ A, A ⊆ chosen P r j ∧ Route P S tag j A ∧ ∀ h, touches P A h ↔ j ≠ h := by
  let s := (chosen P r j).powerset.filter (Route P S tag j)
  have non : s.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),.start⟩⟩
  obtain ⟨A,ha,maximal⟩ := exists_max_image s Finset.card non
  obtain ⟨sub,walk⟩ := mem_filter.mp ha
  have small := mem_powerset.mp sub
  refine ⟨A,small,walk,?_⟩
  have hit (h) : touches P A h → j ≠ h := by
    rintro ⟨i,hi⟩
    exact (a.hit h j).mp ⟨i,small hi⟩
  intro h
  refine ⟨hit h,?_⟩
  intro ne
  by_contra missing
  let rest := univ.filter fun k => k ≠ j ∧ ¬touches P A k
  have hr : rest.Nonempty := ⟨h,mem_filter.mpr ⟨mem_univ _,Ne.symm ne,missing⟩⟩
  let k := rest.min' hr
  obtain ⟨kj,new⟩ := (mem_filter.mp (min'_mem rest hr)).2
  have least : firstMissing P j A k := by
    refine ⟨kj,new,?_⟩
    intro l lt lj
    by_contra no
    exact lt.not_ge (min'_le rest l (mem_filter.mpr ⟨mem_univ _,lj,no⟩))
  obtain ⟨i,hi⟩ := (a.hit k j).mpr (Ne.symm kj)
  have incl : insert (atRow P k i) A ⊆ chosen P r j := insert_subset hi small
  have step := Route.step k i walk least (a.guard incl)
  have inc := maximal _ (mem_filter.mpr ⟨mem_powerset.mpr incl,step⟩)
  have fresh : atRow P k i ∉ A := fun e => new ⟨i,e⟩
  rw [card_insert_of_notMem fresh] at inc
  omega
theorem Cover.retain (a : Cover P S tag r) (sub : A ⊆ chosen P r j)
    (full : ∀ h, touches P A h ↔ j ≠ h) {h k : H} {i : I}
    (ne : h ≠ k) (e : P h i = P k i) (hi : atRow P h i ∈ chosen P r j) :
    atRow P h i ∈ A := by
  by_contra no
  have same : atRow P h i = atRow P k i := by simp [atRow,e]
  have dup (g) (eq : atRow P h i = atRow P g i) : many P r j g := by
    have hg : atRow P g i ∈ chosen P r j := eq ▸ hi
    obtain ⟨l,hl⟩ := (full g).mpr ((a.hit g j).mp ⟨i,hg⟩)
    refine ⟨i,l,?_,hg,sub hl⟩
    intro il
    apply no
    rwa [eq,il]
  exact ne (a.single j h k (dup h rfl) (dup k same))
structure Selection (P S : Fam) (tag : I → I) (F : H → Block) : Prop where
  route : ∀ j, Route P S tag j (F j)
  guarded : ∀ j, Guard P S tag j (F j)
  full : ∀ j h, touches P (F j) h ↔ j ≠ h
  separate : ∀ i j, i ≠ j → Disjoint (F i) (F j)
  required : ∀ h k i, h ≠ k → P h i = P k i → ∃ j, atRow P h i ∈ F j
theorem Cover.select (a : Cover P S tag r) :
    ∃ F : H → Block, Selection P S tag F ∧ ∀ j, F j ⊆ chosen P r j := by
  choose F sub paths full using a.route
  refine ⟨F,⟨paths,fun j => a.guard (sub j),full,?_,?_⟩,sub⟩
  · intro i j ne
    exact disjoint_left.mpr fun _ x y =>
      disjoint_left.mp (a.different _ _ ne) (sub i x) (sub j y)
  intro h k i ne eq
  obtain ⟨j,hj⟩ := a.required h k i ne eq
  exact ⟨j,a.retain (sub j) (full j) ne eq hj⟩
theorem selection {X Y Z W : Seq} {c : H → ℚ}
    (m : Match P S X Y Z W c) (t : tags tag X Y) :
    ∃ F, Selection P S tag F ∧ ∀ j, ∀ p ∈ F j, Z p.1 + Y p.2 = c j := by
  obtain ⟨_,a,val⟩ := produces m t
  obtain ⟨F,ok,sub⟩ := a.select
  exact ⟨F,ok,fun j p hp => val j p (sub _ hp)⟩
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
open scoped Classical
def slots (S : Fam) (tag : I → I) (t : I) :=
  (univ.filter fun p : H × I => tag (S p.1 p.2) = t).card
def fibre (tag : I → I) (t : I) := univ.filter fun i => tag i = t
theorem slots_eq (S : Fam) (tag : I → I) (t : I) :
    slots S tag t = 6 * (fibre tag t).card := by
  have eq : slots S tag t = ((univ : Finset H) ×ˢ fibre tag t).card := by
    unfold slots
    refine card_bij (fun p _ => (p.1,S p.1 p.2)) ?_ ?_ ?_
    · intro p hp
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩⟩
    · rintro ⟨h,i⟩ _ ⟨k,j⟩ _ e
      change (h,S h i) = (k,S k j) at e
      obtain ⟨rfl,r⟩ := Prod.mk.inj e
      exact Prod.ext rfl ((S h).injective r)
    rintro ⟨h,i⟩ hi
    obtain ⟨j,rfl⟩ := (S h).surjective i
    exact ⟨(h,j),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_product.mp hi).2).2⟩,rfl⟩
  rw [eq,card_product,card_univ,Fintype.card_fin]
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
theorem secondary (m : Match P S X Y Z W c) (h k : H) (i j : I)
    (e : tag (S h i) = tag (S k j)) (six : slots S tag (tag (S h i)) = 6) :
    Z i + W (P h i) = Z j + W (P k j) := by
  rw [slots_eq] at six
  have one : (fibre tag (tag (S h i))).card ≤ 1 := by omega
  have same : S h i = S k j := card_le_one.mp one _
    (mem_filter.mpr ⟨mem_univ _,rfl⟩) _ (mem_filter.mpr ⟨mem_univ _,e.symm⟩)
  rw [m.dual h i,m.dual k j,same]
theorem idempotent (a b i : I) :
    merge a b (merge a b i) = merge a b i := by
  unfold merge
  split_ifs <;> simp_all
theorem first_chart (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i) (h : H) (i : I) :
    X i + Y (P h i) = X (tag (S h i)) + Y (tag (S h i)) :=
  (m.add h i).trans ((t _ _).mp (fix _).symm)
theorem marked_chart (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i) (h : H) (i : I) (j : H)
    (mark : Z i + Y (P h i) = c j) :
    c j + (X i - Z i) = X (tag (S h i)) + Y (tag (S h i)) := by
  linarith only [mark,first_chart m t fix h i]
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
abbrev Value := ℚ × ℚ
def arithmetic : DiffWalk.Arithmetic Value where
  sum := (· + ·)
  sub := (· - ·)
  reverse a b c d e := by
    change a - b = c - d at e
    simpa only [neg_sub] using congrArg Neg.neg e
  swap a b c d e := by
    change a - b = c - d at e
    calc
      a - c = (a - b) + (b - c) := by abel
      _ = b - d := by rw [e]; abel
  cancel a b c e := by
    change a - b = a - c at e
    exact sub_right_inj.mp e
  sameL a b c := by abel
  sameR a b c := by abel
  cross a b c d e := by
    change a + b = c + d at e
    calc
      a - c = (a + b) - (c + b) := by abel
      _ = d - b := by rw [e]; abel
def plain (x : Seq) : I → Value := fun i => (x i,0)
def symbolAxis (tag : I → I) (X Y : Seq) (i : I) : Value :=
  (X i + Y i, ((if tag i = i then 0 else i.val + 1 : ℕ) : ℚ))
def levelAxis (c : H → ℚ) (i : I) : Value :=
  if u : i.val < 6 then (c ⟨i.val,u⟩,0) else (0,1)
structure Relabel where
  row : Equiv.Perm I
  col : Equiv.Perm I
  sym : Equiv.Perm I
  lab : Equiv.Perm H
def axis (r : Relabel) (tag : I → I) (X Y Z W : Seq) (c : H → ℚ) (a : ℕ) : I → Value :=
  if a = 1 then plain Y ∘ r.col.symm else if a = 2 then plain Z ∘ r.row.symm else
  if a = 3 then plain (fun i => X i - Z i) ∘ r.row.symm else
  if a = 4 then symbolAxis tag X Y ∘ r.sym.symm else if a = 5 then levelAxis (c ∘ r.lab.symm) else
  if a = 6 then plain W ∘ r.col.symm else plain X ∘ r.row.symm
def readAxis (f : I → Value) (n : ℕ) : Value :=
  if u : n < 7 then f ⟨n,u⟩ else 0
theorem read_fin (f : I → Value) (i : I) : readAxis f i.val = f i := by
  exact dif_pos i.isLt
theorem plain_inj {x : Seq} (h : Injective x) : Injective (plain x) :=
  fun _ _ eq => h (congrArg Prod.fst eq)
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
theorem sym_inj (t : tags tag X Y) : Injective (symbolAxis tag X Y) := by
  intro i j e
  unfold symbolAxis at e
  obtain ⟨x,y⟩ := Prod.mk.inj e
  have same := (t _ _).mpr x
  have p := Nat.cast_inj.mp y
  split_ifs at p with hi hj
  · exact hi.symm.trans (same.trans hj)
  exact Fin.ext (Nat.succ.inj p)
theorem level_inj (ci : Injective c) : Injective (levelAxis c) := by
  intro i j e
  unfold levelAxis at e
  split_ifs at e with hi hj hj
  · exact Fin.ext (congrArg (fun a : H => a.val) (ci (congrArg Prod.fst e)))
  · exact (zero_ne_one (congrArg Prod.snd e : (0:ℚ) = 1)).elim
  · exact (one_ne_zero (congrArg Prod.snd e : (1:ℚ) = 0)).elim
  · exact (show ∀ i j : I, ¬i.val < 6 → ¬j.val < 6 → i = j by decide) i j hi hj
theorem injective (r : Relabel) (m : Match P S X Y Z W c) (t : tags tag X Y) (a : ℕ) :
    Injective (axis r tag X Y Z W c a) := by
  unfold axis
  split_ifs
  · exact (plain_inj m.yi).comp r.col.symm.injective
  · exact (plain_inj m.zi).comp r.row.symm.injective
  · exact (plain_inj m.diff).comp r.row.symm.injective
  · exact (sym_inj t).comp r.sym.symm.injective
  · exact level_inj (m.ci.comp r.lab.symm.injective)
  · exact (plain_inj m.wi).comp r.col.symm.injective
  · exact (plain_inj m.xi).comp r.row.symm.injective
def Encodes (n : ℕ) (r : Relabel) (P S : Fam) (tag : I → I) (F : H → Block) : Prop :=
  ∀ e, e < 49 → DiffWalk.tag n e < 7 → ∃ (h : H) (i : I),
    e/7 = (r.row i).val ∧ e%7 = (r.col (P h i)).val ∧ DiffWalk.tag n e = (r.sym (tag (S h i))).val ∧
    (DiffWalk.target n e < 6 → ∃ j : H, DiffWalk.target n e = (r.lab j).val ∧ atRow P h i ∈ F j) ∧
    (DiffWalk.unique n e = 1 → slots S tag (tag (S h i)) = 6)
variable {r : Relabel} {F : H → Block} {n : ℕ}
set_option maxHeartbeats 1500000 in
theorem labelling (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i)
    (fit : ∀ j, ∀ p ∈ F j, Z p.1 + Y p.2 = c j) (tab : Encodes n r P S tag F) :
    Nonempty (DiffWalk.Labelling n arithmetic) := by
  let f := fun a => readAxis (axis r tag X Y Z W c a)
  have r0 (i : I) : f 0 (r.row i).val = (X i,0) := by
    change readAxis (plain X ∘ r.row.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  have r1 (i : I) : f 1 (r.col i).val = (Y i,0) := by
    change readAxis (plain Y ∘ r.col.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  have r2 (i : I) : f 2 (r.row i).val = (Z i,0) := by
    change readAxis (plain Z ∘ r.row.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  have r3 (i : I) : f 3 (r.row i).val = (X i - Z i,0) := by
    change readAxis (plain (fun i => X i - Z i) ∘ r.row.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  have r4 (i : I) : f 4 (r.sym (tag i)).val = (X (tag i) + Y (tag i),0) := by
    change readAxis (symbolAxis tag X Y ∘ r.sym.symm) _ = _
    rw [read_fin,comp_apply,Equiv.symm_apply_apply,symbolAxis,if_pos (fix i),Nat.cast_zero]
  have r5 (j : H) : f 5 (r.lab j).val = (c j,0) := by
    change readAxis (levelAxis (c ∘ r.lab.symm)) (r.lab j).castSucc.val = _
    rw [read_fin,levelAxis,dif_pos (show (r.lab j).castSucc.val < 6 from (r.lab j).isLt)]
    change (c (r.lab.symm (r.lab j)),(0:ℚ)) = _
    rw [Equiv.symm_apply_apply]
  have r6 (i : I) : f 6 (r.col i).val = (W i,0) := by
    change readAxis (plain W ∘ r.col.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  refine ⟨⟨f,?_,?_,?_,?_,?_⟩⟩
  · intro a i j hi hj e
    simp only [f,readAxis,dif_pos hi,dif_pos hj] at e
    exact congrArg Fin.val (injective r m t a e)
  · intro e he ht
    obtain ⟨h,i,ri,ci,ti,_,_⟩ := tab e he ht
    rw [ri,ci,ti,r0,r1,r4]
    exact Prod.ext (first_chart m t fix h i) (zero_add (0:ℚ))
  · intro e he ht hu
    obtain ⟨h,i,ri,ci,_,label,_⟩ := tab e he ht
    obtain ⟨j,jj,p⟩ := label hu
    rw [ri,ci,jj,r2,r1,r5]
    exact Prod.ext (fit j _ p) (zero_add (0:ℚ))
  · intro e he ht hu
    obtain ⟨h,i,ri,_,ti,label,_⟩ := tab e he ht
    obtain ⟨j,jj,p⟩ := label hu
    rw [ri,ti,jj,r5,r3,r4]
    exact Prod.ext (marked_chart m t fix h i j (fit j _ p)) (zero_add (0:ℚ))
  · intro e g he hg ht eq u _
    obtain ⟨h,i,ri,ci,ti,_,single⟩ := tab e he ht
    obtain ⟨k,j,rj,cj,tj,_,_⟩ := tab g hg (eq ▸ ht)
    have same : tag (S h i) = tag (S k j) := r.sym.injective (Fin.ext (ti.symm.trans (eq.trans tj)))
    rw [ri,ci,rj,cj,r2,r2,r6,r6]
    exact Prod.ext (secondary m h k i j same (single u)) rfl
theorem excludes (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i)
    (fit : ∀ j, ∀ p ∈ F j, Z p.1 + Y p.2 = c j) (tab : Encodes n r P S tag F)
    (proof : ℕ) (ok : DiffWalk.test n proof = true) : False := by
  obtain ⟨L⟩ := labelling m t fix fit tab
  exact L.exclude proof ok
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
open scoped Classical
theorem initial (a : Equiv.Perm I) (T : Finset I)
    (down : ∀ {i j}, i ≤ j → a j ∈ T → a i ∈ T) (i : I) :
    a i ∈ T ↔ i.val < T.card := by
    constructor
    · intro yes
      have sub : (Iic i).image a ⊆ T := by
        intro u hu
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
        exact down (mem_Iic.mp hj) yes
      have le := card_le_card sub
      rw [card_image_of_injective _ a.injective,Fin.card_Iic] at le
      exact le
    intro lt
    by_contra no
    have sub : T.image a.symm ⊆ Iio i := by
      intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      apply mem_Iio.mpr
      by_contra! ge
      exact no (down ge (by rwa [a.apply_symm_apply]))
    have le := card_le_card sub
    rw [card_image_of_injective _ a.symm.injective,Fin.card_Iio] at le
    exact lt.not_ge le
structure Sorted (T : Finset I) (x : Seq) (r : Equiv.Perm I) : Prop where
  first : ∀ i, (r i).val < T.card ↔ i ∈ T
  less : ∀ i j, (i ∈ T ↔ j ∈ T) → (r i < r j ↔ x i < x j)
theorem sort (T : Finset I) (x : Seq)
    (xi : ∀ i j, (i ∈ T ↔ j ∈ T) → x i = x j → i = j) :
    ∃ r, Sorted T x r := by
  let part := fun i : I => if i ∈ T then (0:ℕ) else 1
  let key := fun i => toLex (part i,x i)
  let a := Tuple.sort key
  have mono {i j : I} (le : i ≤ j) :
      part (a i) ≤ part (a j) ∧ (part (a i) = part (a j) → x (a i) ≤ x (a j)) :=
    Prod.Lex.toLex_le_toLex'.mp (Tuple.monotone_sort key le)
  have ord (i) : a i ∈ T ↔ i.val < T.card := by
    apply initial
    intro j k le hk
    by_contra no
    have v := (mono le).1
    simp [part,no,hk] at v
  have same (i j) (mem : i ∈ T ↔ j ∈ T) (le : a.symm i ≤ a.symm j) : x i ≤ x j := by
    have u := (mono le).2
    rw [a.apply_symm_apply,a.apply_symm_apply] at u
    exact u (by simp only [part,mem])
  refine ⟨a.symm,⟨?_,?_⟩⟩
  · intro i
    rw [← ord,a.apply_symm_apply]
  intro i j mem
  constructor
  · intro lt
    exact lt_of_le_of_ne (same _ _ mem lt.le) (fun e => lt.ne (congrArg a.symm (xi _ _ mem e)))
  exact fun lt => lt_of_not_ge (fun ge => lt.not_ge (same _ _ mem.symm ge))
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
structure Ordered (T : Finset I) (r : Relabel) (tag : I → I) (X Y : Seq) : Prop where
  rows : Sorted T X r.row
  cols : Sorted T Y r.col
  tags_lt : ∀ i j, r.sym (tag i) < r.sym (tag j) ↔ X i + Y i < X j + Y j
  compressed : univ.image (fun i => r.sym (tag i)) =
    univ.filter fun i : I => i.val < (univ.image tag).card
theorem ranked (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i) (T : Finset I) (g : Equiv.Perm H) :
    ∃ r, Ordered T r tag X Y ∧ r.lab = g := by
  obtain ⟨x,hx⟩ := sort T X (fun _ _ _ e => m.xi e)
  obtain ⟨y,hy⟩ := sort T Y (fun _ _ _ e => m.yi e)
  let u := fun i => X i + Y i
  let kept := univ.image tag
  have inK (i) : tag i ∈ kept := mem_image_of_mem _ (mem_univ i)
  have eq (i) : u (tag i) = u i := (t _ _).mp (fix i)
  have bound : 6 ≤ kept.card := by
    have sub : univ.image u ⊆ kept.image u := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨tag i,inK i,eq i⟩
    exact m.sz.trans ((card_le_card sub).trans card_image_le)
  have uniq (i j) (mem : i ∈ kept ↔ j ∈ kept) (e : u i = u j) : i = j := by
    by_cases hi : i ∈ kept
    · have hi' (k) (hk : k ∈ kept) : tag k = k := by
        obtain ⟨l,_,rfl⟩ := mem_image.mp hk
        exact fix l
      exact (hi' i hi).symm.trans (((t i j).mpr e).trans (hi' j (mem.mp hi)))
    have small : (univ \ kept).card ≤ 1 := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    exact card_le_one.mp small _ (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
      _ (mem_sdiff.mpr ⟨mem_univ _,mt mem.mpr hi⟩)
  obtain ⟨z,hz⟩ := sort kept u uniq
  refine ⟨⟨x,y,z,g⟩,⟨hx,hy,?_,?_⟩,rfl⟩
  · intro i j
    have le := hz.less (tag i) (tag j) (iff_of_true (inK i) (inK j))
    rw [eq,eq] at le
    exact le
  change univ.image (z ∘ tag) = univ.filter fun i : I => i.val < kept.card
  rw [← image_image]
  ext i
  obtain ⟨k,rfl⟩ := z.surjective i
  simp only [mem_filter,mem_univ,true_and,hz.first]
  constructor
  · rintro h
    obtain ⟨l,hl,e⟩ := mem_image.mp h
    exact z.injective e ▸ hl
  exact mem_image_of_mem _
theorem increasing {T : Finset I} {r : Relabel} (m : Match P S X Y Z W c)
    (o : Ordered T r tag X Y) (st : stable P T)
    (h k : H) (i j : I) (same : i ∈ T ↔ j ∈ T)
    (ri : r.row i ≤ r.row j) (ci : r.col (P h i) ≤ r.col (P k j))
    (ne : i ≠ j ∨ P h i ≠ P k j) :
    r.sym (tag (S h i)) < r.sym (tag (S k j)) := by
  have cols := (st h i).trans (same.trans (st k j).symm)
  have x := (o.rows.less i j same).mp
  have y := (o.cols.less (P h i) (P k j) cols).mp
  have xi := le_of_not_gt (mt (o.rows.less j i same.symm).mpr ri.not_gt)
  have yi := le_of_not_gt (mt (o.cols.less _ _ cols.symm).mpr ci.not_gt)
  rw [o.tags_lt,← m.add h i,← m.add k j]
  rcases ne with a|a
  · exact add_lt_add_of_lt_of_le (x (lt_of_le_of_ne ri (r.row.injective.ne a))) yi
  exact add_lt_add_of_le_of_lt xi (y (lt_of_le_of_ne ci (r.col.injective.ne a)))
end J.Cut.Projected

namespace J.Cut.Projected
def point (r : Relabel) (e : ℕ) : Point :=
  (r.row.symm ⟨e/7%7,Nat.mod_lt _ (by decide)⟩,r.col.symm ⟨e%7,Nat.mod_lt _ (by decide)⟩)
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
def simple (tag : I → I) := tag = id ∨ ∃ i j, i < j ∧ tag = merge i j
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
def rankedP (r : Relabel) (P : Fam) : Fam :=
  fun h => (r.row.symm.trans (P (r.lab.symm h))).trans r.col
def rankedS (r : Relabel) (S : Fam) (tag : I → I) : H → I → I :=
  fun h i => r.sym (tag (S (r.lab.symm h) (r.row.symm i)))
def symbolPerm (r : Relabel) (S : Fam) : Fam :=
  fun h => (r.row.symm.trans (S (r.lab.symm h))).trans r.sym
def symbolTag (r : Relabel) (tag : I → I) : I → I :=
  fun i => r.sym (tag (r.sym.symm i))
def level (d i : I) : I :=
  ⟨i.val - (if d < i then 1 else 0),by omega⟩
structure Profile (n : ℕ) (p : Fam) (s : H → I → I) : Prop where
  cut : ∀ h i, (p h i).val < n ↔ i.val < n
  same : ∀ h k i, p h i = p k i → s h i = s k i
  increasing : ∀ (h k : H) (i j : I), (i.val < n ↔ j.val < n) → i ≤ j →
    p h i ≤ p k j → i ≠ j ∨ p h i ≠ p k j → s h i < s k j
  levels : ∃ d : I, ∀ h, ∃ q : Equiv.Perm I, ∀ i, s h i = level d (q i)
def liftRank (d i : I) : I := if i = 6 then d else if i < d then i else i+1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem level_perm (d : I) :
    ∃ q : Equiv.Perm I, ∀ i, level d (q i) = if i = 6 then d else i := by
  have distinct : ∀ a i j : I, liftRank a i = liftRank a j → i = j := by decide
  have order : ∀ a i : I, level a (liftRank a i) = if i = 6 then a else i := by decide
  have inj : Injective (liftRank d) := fun i j => distinct d i j
  exact ⟨Equiv.ofBijective _ ⟨inj,Finite.injective_iff_surjective.mp inj⟩,order d⟩
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
  {r : Relabel} {T : Finset I}
theorem duplicate (a : simple tag) (o : Ordered T r tag X Y) :
    ∃ d : I, ∀ i, r.sym (tag i) = if r.sym i = 6 then d else r.sym i := by
  rcases a with rfl|⟨x,y,xy,rfl⟩
  · refine ⟨6,fun i => ?_⟩
    dsimp only [id_eq]
    split <;> first | assumption | rfl
  have low : 6 ≤ (univ.image (merge x y)).card := by
    have sz : (univ.erase y).card = 6 := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    rw [← sz]
    apply card_le_card
    intro i hi
    exact mem_image.mpr ⟨i,mem_univ _,by rw [merge,if_neg (mem_erase.mp hi).1]⟩
  have endY : r.sym y = 6 := by
    have no : ¬(r.sym y).val < (univ.image (merge x y)).card := by
      intro small
      have mem : r.sym y ∈ univ.filter (fun i : I => i.val < (univ.image (merge x y)).card) :=
        mem_filter.mpr ⟨mem_univ _,small⟩
      rw [← o.compressed] at mem
      obtain ⟨i,_,e⟩ := mem_image.mp mem
      have v := r.sym.injective e
      unfold merge at v
      split at v <;> grind only
    exact (show ∀ i : I, ¬i.val < 6 → i = 6 by decide) _ (fun e => no (e.trans_le low))
  refine ⟨r.sym x,fun i => ?_⟩
  by_cases yi : i = y
  · simp [yi,endY,merge]
  have ne : r.sym i ≠ 6 := endY ▸ r.sym.injective.ne yi
  simp [merge,yi,ne]
theorem histogram (S : Fam) (a : simple tag) (o : Ordered T r tag X Y) :
    ∃ d : I, ∀ h, ∃ q : Equiv.Perm I, ∀ i, rankedS r S tag h i = level d (q i) := by
  obtain ⟨d,du⟩ := duplicate a o
  obtain ⟨q,eq⟩ := level_perm d
  refine ⟨d,fun h => ⟨(symbolPerm r S h).trans q,fun i => ?_⟩⟩
  rw [Equiv.trans_apply,eq]
  exact du _
theorem profile (m : Match P S X Y Z W c) (t : tags tag X Y)
    (a : simple tag) (o : Ordered T r tag X Y) (st : stable P T) :
    Profile T.card (rankedP r P) (rankedS r S tag) := by
  have raw (h i) : rankedP r P h i = r.col (P (r.lab.symm h) (r.row.symm i)) := rfl
  have start (i : I) : i.val < T.card ↔ r.row.symm i ∈ T := by
    rw [← o.rows.first,r.row.apply_symm_apply]
  refine ⟨?_,?_,?_,histogram S a o⟩
  · intro h i
    rw [raw,o.cols.first,st (r.lab.symm h) (r.row.symm i),start i]
  · intro h k i e
    simp only [raw,r.col.injective.eq_iff] at e
    unfold rankedS
    apply congrArg r.sym
    rw [t _ _,← m.add,← m.add,e]
  intro h k i j same ri ci ne
  have block := (start i).symm.trans (same.trans (start j))
  have row : r.row (r.row.symm i) ≤ r.row (r.row.symm j) := by simpa using ri
  have diff : r.row.symm i ≠ r.row.symm j ∨
      P (r.lab.symm h) (r.row.symm i) ≠ P (r.lab.symm k) (r.row.symm j) := by
    rcases ne with e|e
    · exact .inl (r.row.symm.injective.ne e)
    exact .inr fun eq => e (congrArg r.col eq)
  exact increasing m o st _ _ _ _ block row ci diff
theorem changeLab (o : Ordered T r tag X Y) (g : Equiv.Perm H) :
    Ordered T {r with lab := g} tag X Y :=
  ⟨o.rows,o.cols,o.tags_lt,o.compressed⟩
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
open scoped Classical
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
  {r : Relabel} {F : H → Block} {n : ℕ} {T : Finset I}
theorem rename_matchings (m : Match P S X Y Z W c) (f : Equiv.Perm H) :
    Match (P ∘ f) (S ∘ f) X Y Z W (c ∘ f) := by
  refine ⟨fun h => m.add (f h),fun h => m.dual (f h),m.xi,m.yi,m.zi,m.wi,
    m.diff,m.sz,m.ci.comp f.injective,?_,?_⟩
  · intro h j
    exact (m.cover (f h) (f j)).trans (not_congr f.injective.eq_iff)
  have omitted (x : ℚ) (no : ∀ j, (c ∘ f) j ≠ x) : ∀ j, c j ≠ x := by
    intro j
    obtain ⟨k,rfl⟩ := f.surjective j
    exact no k
  intro u h k ne i lh common rh
  exact m.apart (f h) (f k) (f.injective.ne ne) i
    (lh.imp_left (omitted _)) common (rh.imp_left (omitted _))
theorem sorted_missing (m : Match P S X Y Z W c) (st : stable P T) :
    ∃ tag r, simple tag ∧ tags tag X Y ∧ Ordered T r tag X Y ∧
      ∀ g : Equiv.Perm H,
        let u := {r with lab := g}
        Profile T.card (rankedP u P) (rankedS u S tag) := by
  have names : ∃ tag, simple tag ∧ tags tag X Y := by
    rcases labels m with yes|⟨i,j,ij,yes⟩
    · exact ⟨id,.inl rfl,yes⟩
    exact ⟨_,.inr ⟨i,j,ij,rfl⟩,yes⟩
  obtain ⟨tag,sh,t⟩ := names
  have idem : ∀ i, tag (tag i) = tag i := by
    rcases sh with rfl|⟨i,j,_,rfl⟩
    · exact fun _ => rfl
    exact idempotent i j
  obtain ⟨r,ord,_⟩ := ranked m t idem T (Equiv.refl _)
  refine ⟨tag,r,sh,t,ord,?_⟩
  intro g u
  exact profile m t sh (changeLab ord g) st
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
open scoped Classical
structure Regular (p : Fam) : Prop where
  distinct : Injective p
  rectangle : ∀ a b c d, a ≠ b →
    (∀ i, (p a i = p b i ∧ p c i = p d i) ∨
      (p a i = p c i ∧ p b i = p d i)) → a = c
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
  {r : Relabel} {F : H → Block} {T : Finset I}
theorem regular (m : Match P S X Y Z W c) (r : Relabel) : Regular (rankedP r P) := by
  let p := rankedP r P
  let q := P ∘ r.lab.symm
  have v := rename_matchings m r.lab.symm
  have eq (h k i) : p h (r.row i) = p k (r.row i) ↔ q h i = q k i := by
    simp [p,q,rankedP]
  have indep := (three_trades X Y Z W _ _ v.add v.dual
    (no_trade _ _ v.ci v.cover v.apart)).1
  refine ⟨?_,?_⟩
  · intro h k same
    by_contra ne
    obtain ⟨i,hi⟩ := (v.cover h k).mpr (Ne.symm ne)
    have z := (eq h k i).mp (Equiv.congr_fun same _)
    have g : Z i + Y (q k i) = (c ∘ r.lab.symm) k := by rw [← z]; exact hi
    exact (v.cover k k).mp ⟨i,g⟩ rfl
  intro a b d e ne switches
  apply no_rectangle q indep a b d e ne
  intro i
  have g := switches (r.row i)
  exact (g.imp (And.imp (eq _ _ _).mp (eq _ _ _).mp)
    (And.imp (eq _ _ _).mp (eq _ _ _).mp))
theorem two_counts (m : Match P S X Y Z W c) (r : Relabel)
    (cut : ∀ h i, (rankedP r P h i).val < 5 ↔ i.val < 5) :
    let T := univ.filter fun h => rankedP r P h 5 = 5
    2 ≤ T.card ∧ T.card ≤ 4 := by
  have mem : ∀ i : I, i ∈ ({5,6} : Finset I) ↔ ¬i.val < 5 := by decide
  have closed (h) : rankedP r P h 5 ∈ ({5,6} : Finset I) ∧
      rankedP r P h 6 ∈ ({5,6} : Finset I) :=
    ⟨(mem _).mpr (mt (cut h 5).mp (by decide)),(mem _).mpr (mt (cut h 6).mp (by decide))⟩
  have v := rename_matchings m r.lab.symm
  have count := two_cut _ _ v.cover v.apart (rankedP r P) (fun _ => r.row.symm)
    (Z ∘ r.row.symm) (Y ∘ r.col.symm) (by intro h i; simp [rankedP]) 5 6 (by decide) closed
  exact ⟨count.1,count.2.1⟩
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
open scoped Classical
def Classes (p : Fam) :=
  let T := univ.filter fun h => p h 5 = 5
  2 ≤ T.card ∧ T.card ≤ 4
def PairShape (p : Fam) (s : H → I → I) :=
  ∃ a b x d : I, a < b ∧ a < x ∧ b < d ∧ x < d ∧
    ∀ h, (p h 5 = 5 ∧ p h 6 = 6 ∧ s h 5 = a ∧ s h 6 = d) ∨
      (p h 5 = 6 ∧ p h 6 = 5 ∧ s h 5 = b ∧ s h 6 = x)
theorem Profile.small_pair {p : Fam} {s : H → I → I}
    (f : Profile 5 p s) (count : Classes p) : PairShape p s := by
  have small : ∀ i : I, ¬i.val < 5 ↔ i = 5 ∨ i = 6 := by decide
  have cases' (h) : (p h 5 = 5 ∧ p h 6 = 6) ∨ (p h 5 = 6 ∧ p h 6 = 5) := by
    have x := (small _).mp (mt (f.cut h 5).mp (by decide))
    have y := (small _).mp (mt (f.cut h 6).mp (by decide))
    have ne := (p h).injective.ne (show (5:I) ≠ 6 by decide)
    grind only
  let T := univ.filter fun h => p h 5 = 5
  have c : 2 ≤ T.card ∧ T.card ≤ 4 := count
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < T.card by omega)
  have gap : 0 < (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨k,hk⟩ := card_pos.mp gap
  have h5 := (mem_filter.mp hh).2
  have k5 : p k 5 ≠ 5 := fun e => (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have h6 := ((cases' h).resolve_right (by
    rintro ⟨a,_⟩
    exact (show (5:I) ≠ 6 by decide) (h5.symm.trans a))).2
  obtain ⟨k5',k6⟩ := (cases' k).resolve_left (fun a => k5 a.1)
  have ne : (5:I) ≠ 6 := by decide
  refine ⟨s h 5,s k 5,s k 6,s h 6,?_,?_,?_,?_,?_⟩
  · exact f.increasing h k 5 5 Iff.rfl le_rfl
      (by rw [h5,k5'];decide) (.inr (by rw [h5,k5'];exact ne))
  · exact f.increasing h k 5 6 (by decide) (by decide)
      (by simpa only [h5,k6] using (le_refl (5:I))) (.inl ne)
  · exact f.increasing k h 5 6 (by decide) (by decide)
      (by simpa only [k5',h6] using (le_refl (6:I))) (.inl ne)
  · exact f.increasing k h 6 6 Iff.rfl le_rfl
      (by rw [k6,h6];decide) (.inr (by rw [k6,h6];exact ne))
  intro g
  rcases cases' g with ⟨i,j⟩|⟨i,j⟩
  · exact .inl ⟨i,j,f.same _ _ _ (i.trans h5.symm),f.same _ _ _ (j.trans h6.symm)⟩
  exact .inr ⟨i,j,f.same _ _ _ (i.trans k5'.symm),f.same _ _ _ (j.trans k6.symm)⟩
end J.Cut.Projected

namespace J.Cut.Projected.Cert
open Finset Function Projection
open DiffWalk.Cat
def spot (r : Relabel) (p : Point) : ℕ := 7*(r.row p.1).val + (r.col p.2).val
theorem spot_injective (r : Relabel) : Injective (spot r) := by
  intro x y eq
  unfold spot at eq
  have rx : (r.row x.1).val = (r.row y.1).val := by omega
  have cx : (r.col x.2).val = (r.col y.2).val := by omega
  exact Prod.ext (r.row.injective (Fin.ext rx)) (r.col.injective (Fin.ext cx))
def allowed (r : Relabel) (F : H → Block) (j e : ℕ) : Prop :=
  ∃ (k : H) (p : Point), j = (r.lab k).val ∧ e = spot r p ∧ p ∈ F k
theorem allowed_iff (r : Relabel) (F : H → Block) (j : H) (p : Point) :
    allowed r F (r.lab j).val (spot r p) ↔ p ∈ F j := by
  constructor
  · rintro ⟨k,q,b,c,d⟩
    obtain rfl := r.lab.injective (Fin.ext b)
    obtain rfl := spot_injective r c
    exact d
  exact fun u => ⟨j,p,rfl,rfl,u⟩
def Maps (n : ℕ) (r : Relabel) (P S : Fam) (t : I → I) : Prop :=
  ∀ h i, entry n (r.lab h).val (r.row i).val =
    (r.col (P h i)).val + 8*(r.sym (t (S h i))).val
variable {P S : Fam} {t : I → I} {r : Relabel} {F : H → Block} {n : ℕ}
theorem Maps.c (u : Maps n r P S t) (h i) :
    col n (r.lab h).val (r.row i).val = (r.col (P h i)).val := by
  rw [col,u h i]
  omega
theorem Maps.s (u : Maps n r P S t) (h i) :
    DiffWalk.Cat.rank n (r.lab h).val (r.row i).val = (r.sym (t (S h i))).val := by
  rw [DiffWalk.Cat.rank,u h i]
  omega
theorem Maps.loc (u : Maps n r P S t) (h i) :
    DiffWalk.Cat.loc n (r.lab h).val (r.row i).val = spot r (atRow P h i) := by
  rw [DiffWalk.Cat.loc,u.c]
  rfl
theorem Maps.owner (u : Maps n r P S t) (h : H) (p : Point) :
    (own n (spot r p)).testBit (r.lab h).val = true ↔ atRow P h p.1 = p := by
  have d : spot r p / 7 = (r.row p.1).val := by unfold spot; omega
  have m : spot r p % 7 = (r.col p.2).val := by unfold spot; omega
  rw [bitOwn,d,m,u.c,and_iff_right (r.lab h).isLt]
  constructor
  · intro eq
    exact Prod.ext rfl (r.col.injective (Fin.ext eq))
  intro eq
  have f : P h p.1 = p.2 := congrArg Prod.snd eq
  rw [f]
theorem Maps.twice (u : Maps n r P S t) (j : H) {h : ℕ}
    (d : Duplicates n (allowed r F) (r.lab j).val h) :
    ∃ g : H, h = (r.lab g).val ∧ J.Cut.Projected.twice P (F j) g := by
  obtain ⟨e,f,ne,⟨j₁,p,e₁,rfl,hp⟩,⟨j₂,q,e₂,rfl,hq⟩,a,b⟩ := d
  obtain rfl := r.lab.injective (Fin.ext e₁)
  obtain rfl := r.lab.injective (Fin.ext e₂)
  have hh := ((bitOwn _ _ _).mp a).1
  obtain ⟨g,w⟩ := r.lab.surjective ⟨h,hh⟩
  have eq : (r.lab g).val = h := congrArg Fin.val w
  rw [←eq] at a b
  have i := (u.owner g p).mp a
  have k := (u.owner g q).mp b
  refine ⟨g,eq.symm,p.1,q.1,?_,by rwa [i],by rwa [k]⟩
  intro e
  apply ne
  exact congrArg (spot r) (i.symm.trans (by rw [e,k]))
theorem Maps.separate (u : Maps n r P S t) (s : Selection P S t F)
    (j h k : H) (i l : I)
    (a : atRow P h i ∈ F j) (b : atRow P k l ∈ F j)
    (ne : spot r (atRow P h i) ≠ spot r (atRow P k l)) :
    axes n (r.lab h).val (r.row i).val &&& axes n (r.lab k).val (r.row l).val = 0 := by
  have g := s.guarded j
  have diff : atRow P h i ≠ atRow P k l := fun e => ne (congrArg (spot r) e)
  have row : (r.row i).val ≠ (r.row l).val :=
    fun e => diff (g.rows a b (r.row.injective (Fin.ext e)))
  have c : (r.col (P h i)).val ≠ (r.col (P k l)).val :=
    fun e => diff (g.columns a b (r.col.injective (Fin.ext e)))
  have y : (r.sym (t (S h i))).val ≠ (r.sym (t (S k l))).val := by
    intro eq
    have z := g.primary h k i l a b (r.sym.injective (Fin.ext eq))
    exact row (congrArg (fun v => (r.row v).val) z)
  apply DiffWalk.Cat.disjoint.mpr
  intro m v w
  rw [bitAxes,u.c,u.s] at v w
  omega
theorem num {d : ℕ} (g : Equiv.Perm (Fin d)) (i : ℕ) (hi : i < d) :
    ∃ l, i = (g l).val := by
  obtain ⟨l,e⟩ := g.surjective ⟨i,hi⟩
  exact ⟨l,(congrArg Fin.val e).symm⟩
set_option maxHeartbeats 800000 in
theorem Maps.source (u : Maps n r P S t) (s : Selection P S t F) :
    Source n (allowed r F) := by
  constructor
  · intro h hh i hi
    obtain ⟨g,rfl⟩ := num r.lab h hh
    obtain ⟨v,rfl⟩ := num r.row i hi
    rw [u.c]
    exact Fin.isLt _
  · intro h hh i hi
    obtain ⟨g,rfl⟩ := num r.lab h hh
    obtain ⟨v,rfl⟩ := num r.row i hi
    rw [u.s]
    exact Fin.isLt _
  · intro j hj h hh ne
    obtain ⟨k,rfl⟩ := num r.lab j hj
    obtain ⟨g,rfl⟩ := num r.lab h hh
    have d : k ≠ g := by rintro rfl; exact ne rfl
    obtain ⟨i,hi⟩ := (s.full k g).mpr d
    exact ⟨_,(r.row i).isLt,k,_,rfl,u.loc g i,hi⟩
  · rintro _ _ _ ⟨j,p,rfl,rfl,hp⟩
    cases a : (own n (spot r p)).testBit (r.lab j).val with
    | false => rfl
    | true =>
      have g := (u.owner _ _).mp a
      exact ((s.full j j).mp ⟨p.1,by rwa [g]⟩ rfl).elim
  · rintro _ _ _ _ _ ⟨j,p,rfl,rfl,hp⟩ ⟨k,q,rfl,e,hq⟩
    obtain rfl := spot_injective _ e
    by_cases d : j = k
    · rw [d]
    exact (disjoint_left.mp (s.separate _ _ d) hp hq).elim
  · intro j hj h i k l hh hi hk hl a b ne
    obtain ⟨v,rfl⟩ := num r.lab j hj
    obtain ⟨g,rfl⟩ := num r.lab h hh
    obtain ⟨w,rfl⟩ := num r.lab k hk
    obtain ⟨x,rfl⟩ := num r.row i hi
    obtain ⟨y,rfl⟩ := num r.row l hl
    rw [u.loc,allowed_iff] at a b
    rw [u.loc,u.loc] at ne
    exact u.separate s v g w x y a b ne
  · intro j hj h k p q
    obtain ⟨v,rfl⟩ := num r.lab j hj
    obtain ⟨g,rfl,m⟩ := u.twice _ p
    obtain ⟨w,rfl,o⟩ := u.twice _ q
    rw [(s.guarded v).single _ _ m o]
  intro e he h k ne a b
  obtain ⟨g,rfl⟩ := num r.lab h ((bitOwn _ _ _).mp a).1
  obtain ⟨w,rfl⟩ := num r.lab k ((bitOwn _ _ _).mp b).1
  let p := point r e
  have eq : e = spot r p := by
    simp only [spot,p,point,Equiv.apply_symm_apply]
    omega
  have og := (u.owner g p).mp (by rwa [←eq])
  have ow := (u.owner w p).mp (by rwa [←eq])
  have neq : g ≠ w := by rintro rfl; exact ne rfl
  have same : P g p.1 = P w p.1 := congrArg Prod.snd (og.trans ow.symm)
  obtain ⟨j,c⟩ := s.required g w p.1 neq same
  exact ⟨_,(r.lab j).isLt,j,p,rfl,eq,by rwa [og] at c⟩
end J.Cut.Projected.Cert
namespace J.Cut.Projected.Cert
open Finset Function Projection
open DiffWalk.Cat DiffWalk.Pruned
variable {P S : Fam} {t : I → I} {r : Relabel} {F : H → Block} {n : ℕ}
    {X Y Z W : Seq} {c : H → ℚ}
theorem Maps.six (u : Maps n r P S t) {z : ℕ} {a : I}
    (za : z = (r.sym (t a)).val)
    (only : ∀ i k, i < 7 → k < 7 → DiffWalk.Cat.rank n 0 i = z →
      DiffWalk.Cat.rank n 0 k = z → i = k) : slots S t (t a) = 6 := by
  obtain ⟨h,b⟩ := num r.lab 0 (by decide)
  rw [slots_eq]
  have eq : fibre t (t a) = {a} := by
    ext x
    simp only [fibre,mem_filter,mem_univ,true_and,mem_singleton]
    refine ⟨?_,fun e => congrArg t e⟩
    intro e
    obtain ⟨i,hi⟩ := (S h).surjective x
    obtain ⟨k,hk⟩ := (S h).surjective a
    have same := only _ _ (r.row i).isLt (r.row k).isLt
      (by rw [b,u.s,hi,e,za]) (by rw [b,u.s,hk,za])
    have ik := r.row.injective (Fin.ext same)
    rw [← hi,← hk,ik]
  rw [eq,card_singleton,Nat.mul_one]
theorem Maps.encodes (u : Maps n r P S t) {m : ℕ} (r0 : Realises n (allowed r F) m) :
    Encodes m r P S t F := by
  intro e he ht
  obtain ⟨⟨h,hh,p,q⟩,one,selected⟩ := r0 e he ht
  obtain ⟨g,eq⟩ := num r.lab h hh
  obtain ⟨i,ei⟩ := num r.row (e/7) (by omega)
  rw [eq,ei,u.c] at p
  rw [eq,ei,u.s] at q
  refine ⟨g,i,ei,p.symm,q.symm,?_,fun b => u.six q.symm (one b)⟩
  intro small
  obtain ⟨j,y,yj,ey,mem⟩ := selected small
  have es : e = spot r (atRow P g i) := by
    change e = 7*(r.row i).val + (r.col (P g i)).val
    omega
  have eq' := spot_injective r (es.symm.trans ey)
  exact ⟨j,yj,by rwa [eq']⟩
theorem Maps.impossible (u : Maps n r P S t)
    (m : Match P S X Y Z W c) (names : tags t X Y) (simpleName : simple t)
    {L : List ℕ} {D : List Batch}
    (checked : Fast.zip L D = true) (closed : Closed D) (mem : n ∈ L) : False := by
  obtain ⟨F,s,fit⟩ := selection m names
  have keep : ∀ i, t (t i) = t i := by
    rcases simpleName with rfl|⟨a,b,_,rfl⟩
    · exact fun _ => rfl
    exact idempotent a b
  exact Fast.contradiction_of_mem (u.source s) (arith:=arithmetic)
    (fun _ r0 => labelling m names keep fit (u.encodes r0)) checked closed mem
def OrderedCode (a : ℕ) (P S : Fam) (t : I → I) (r : Relabel) (g : Equiv.Perm H) :=
  ∀ (h : H) (i : I), DiffWalk.Orbit.atCell a h.val i.val =
    (rankedP r P (g h) i).val + 8 * (rankedS r S t (g h) i).val
theorem sameMaps {a b : ℕ} {g : Equiv.Perm H}
    (code : OrderedCode a P S t r g) (same : DiffWalk.Orbit.Same a b) :
    ∃ v : Relabel, Maps b v P S t := by
  obtain ⟨G,R,C,T,gi,ri,ci,ti,shift⟩ := same
  have perm {d : ℕ} (f : Fin d → Fin d) (inj : ∀ i j, f i = f j → i = j) :
      ∃ e : Equiv.Perm (Fin d), ∀ i, f i = e i := by
    have u : Injective f := fun _ _ => inj _ _
    exact ⟨Equiv.ofBijective f ⟨u,Finite.injective_iff_surjective.mp u⟩,fun _ => rfl⟩
  obtain ⟨G',eg⟩ := perm G gi
  obtain ⟨R',er⟩ := perm R ri
  obtain ⟨C',ec⟩ := perm C ci
  obtain ⟨T',et⟩ := perm T ti
  refine ⟨⟨r.row.trans R',r.col.trans C',r.sym.trans T',(r.lab.trans g.symm).trans G'⟩,?_⟩
  intro h i
  have q := shift _ _ _ _ (code (g.symm (r.lab h)) (r.row i))
  simp only [eg,er,ec,et,Equiv.apply_symm_apply,rankedP,rankedS,Equiv.trans_apply,
    Equiv.symm_apply_apply] at q
  exact q
theorem via_catalogue (m : Match P S X Y Z W c) (names : tags t X Y) (kind : simple t)
    {C L : List ℕ} {D : List Batch}
    (covers : DiffWalk.Orbit.Covers C L)
    (checked : Fast.zip C D = true) (closed : Closed D)
    (r : Relabel) (g : Equiv.Perm H) (a : ℕ) (ha : a ∈ L)
    (code : OrderedCode a P S t r g) : False := by
  obtain ⟨b,hb,e⟩ := covers a ha
  obtain ⟨v,u⟩ := sameMaps code e
  exact u.impossible m names kind checked closed hb
end J.Cut.Projected.Cert


/- For each of the five graphs the first 125 indices are occurrence
   masks. The next 275 give internal compatibility. The last 275 give
   compatibility across the two orientations. A vertex uses 30 bits.
   An initial sweep determines triples. Extending each triple one step
   gives the four-cliques, with no further case distinction. -/
namespace J.Cut.Graph
def bits : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, m =>
    if m = 0 then [] else
    let i := m.log2
    i :: bits n (m &&& (2^i-1))
theorem mem_bits {n m i : Nat} (b : m < 2^n) :
    i ∈ bits n m ↔ m.testBit i = true := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by simp at b; exact b
    simp [bits,this]
  | succ n ih =>
    by_cases h : m = 0
    · simp [bits,h]
    have t : m.log2 < n+1 := (Nat.log2_lt h).mpr b
    have p : 2^m.log2 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
    have a : m &&& (2^m.log2 - 1) < 2^n := by
      have q : 0 < 2^m.log2 := Nat.pow_pos (by decide)
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    simp only [bits, if_neg h, List.mem_cons, ih a, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨e,_⟩)
      · exact Nat.testBit_log2 h
      · exact e
    intro e
    have l : i ≤ m.log2 := (Nat.le_log2 h).mpr (Nat.le_of_not_gt fun d => by
      rw [Nat.testBit_lt_two_pow d] at e
      contradiction)
    by_cases f : i = m.log2
    · exact Or.inl f
    · exact Or.inr ⟨e,by omega⟩
def walk (n : Nat) (G : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, m => (bits n m).flatMap fun i =>
    (walk n G k (m &&& G i &&& (2^i-1))).map (i :: ·)
theorem mem_walk {n m : Nat} {G : Nat → Nat} (b : m < 2^n) (xs : List Nat)
    (ord : xs.Pairwise (· > ·))
    (v : ∀ i ∈ xs, m.testBit i = true)
    (e : ∀ i ∈ xs, ∀ j ∈ xs, j < i → (G i).testBit j = true) :
    xs ∈ walk n G xs.length m := by
  induction xs generalizing m with
  | nil => simp [walk]
  | cons i xs ih =>
    obtain ⟨l,o⟩ := List.pairwise_cons.mp ord
    rw [List.length_cons, walk]
    refine List.mem_flatMap.mpr ⟨i,(mem_bits b).mpr (v i (by simp)),List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    refine ih (Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left Nat.and_le_left) b) o ?_ ?_
    · intro j hj
      have u := List.mem_cons_of_mem i hj
      simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨v j u,e i (by simp) j u (l j hj)⟩,l j hj⟩
    · exact fun a ha c hc => e a (List.mem_cons_of_mem i ha) c (List.mem_cons_of_mem i hc)
end J.Cut.Graph

namespace J.Cut.Graph.Low
def look (table m : Nat) :=
  (table >>> (13*((m ^^^ (m-1))%5309))) &&& 8191
def scan (table n : Nat) : Nat → Nat → List Nat
  | 0, m => bits n m
  | k+1, m =>
    if m = 0 then [] else
    let i := look table m
    let r := m &&& (m-1)
    if (r ||| 2^i) = m then i :: scan table n k r
    else bits n m
theorem mem_scan {table n m j : Nat} (k : Nat) (b : m < 2^n) :
    j ∈ scan table n k m ↔ m.testBit j = true := by
  induction k generalizing m with
  | zero => exact mem_bits b
  | succ k ih =>
    by_cases h : m = 0
    · simp [scan,h]
    let r := m &&& (m-1)
    let i := look table m
    have b' : r < 2^n := Nat.lt_of_le_of_lt Nat.and_le_left b
    simp only [scan, if_neg h]
    by_cases e : r ||| 2^i = m
    · rw [if_pos e, List.mem_cons, ih b']
      have u := congrArg (fun a : Nat => a.testBit j) e
      change (r ||| 2^i).testBit j = m.testBit j at u
      rw [← u,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
      exact or_comm.trans (or_congr Iff.rfl eq_comm)
    · rw [if_neg e]; exact mem_bits b
def visit (table n : Nat) (G : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, m => (scan table n 180 m).flatMap fun i =>
    (visit table n G k (m &&& G i)).map (i :: ·)
theorem mem_visit {table n m : Nat} {G : Nat → Nat} (b : m < 2^n) (xs : List Nat)
    (ord : xs.Pairwise (· > ·)) (v : ∀ i ∈ xs, m.testBit i = true)
    (e : ∀ i ∈ xs, ∀ j ∈ xs, j < i → (G i).testBit j = true) :
    xs ∈ visit table n G xs.length m := by
  induction xs generalizing m with
  | nil => simp [visit]
  | cons i xs ih =>
    obtain ⟨l,o⟩ := List.pairwise_cons.mp ord
    rw [List.length_cons, visit]
    refine List.mem_flatMap.mpr ⟨i,(mem_scan _ b).mpr (v i (by simp)),List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    refine ih (Nat.lt_of_le_of_lt Nat.and_le_left b) o ?_ ?_
    · intro j hj
      have u := List.mem_cons_of_mem i hj
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨v j u,e i (by simp) j u (l j hj)⟩
    · exact fun a ha c hc => e a (List.mem_cons_of_mem i ha) c (List.mem_cons_of_mem i hc)
end J.Cut.Graph.Low

namespace J.Cut.Graph.Low
def trim (G : Nat → Nat) : List Nat → Nat → Nat
  | [], m => m
  | i::xs, m => trim G xs (m &&& G i)
def grow (table n : Nat) (G : Nat → Nat) (m : Nat) (xs : List Nat) :=
  (scan table n 180 (trim G xs m)).map (fun i => xs ++ [i])
theorem extend (table n : Nat) (G : Nat → Nat) (k m : Nat) :
    visit table n G (k+1) m = (visit table n G k m).flatMap (grow table n G m) := by
  induction k generalizing m with
  | zero =>
    simp [visit,grow,trim]
    generalize scan table n 180 m = L
    induction L with
    | nil => rfl
    | cons _ _ h => simp [h]
  | succ k ih =>
    rw [visit]
    rw [visit.eq_2 table n G m k]
    simp only [List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,
      Function.comp_def,List.cons_append,grow,trim,ih]
end J.Cut.Graph.Low

namespace J.Cut.Graph.Low
def start (table n : Nat) (G : Nat → Nat) (L : List Nat) (m k : Nat) :=
  L.flatMap fun i => (visit table n G k (m &&& G i)).map (i :: ·)
theorem start_succ (table n : Nat) (G : Nat → Nat) (L : List Nat) (m k : Nat) :
    start table n G L m (k+1) =
      (start table n G L m k).flatMap (grow table n G m) := by
  simp only [start, List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,
    Function.comp_def,List.cons_append,grow,trim,extend]
end J.Cut.Graph.Low

namespace J.Cut.Ordered.Two.Local
open J.Cut.Graph
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def coord (x i : Nat) := (x >>> (3*i)) % 8
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def level (x i : Nat) := (x >>> (4*i)) % 16
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def localMap : Nat := 0x97531
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def vertex (V i : Nat) := (V >>> (30*i)) % 1073741824
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def col (v i : Nat) := coord (v%32768) i
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def sym (v i : Nat) := coord (v/32768) i
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def compatible (i p s j q t : Nat) : Bool :=
  if i = j ∧ p = q then s == t
  else if i ≤ j ∧ p ≤ q then decide (s < t)
  else if j ≤ i ∧ q ≤ p then decide (t < s)
  else true
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def Related (u v m : Nat) :=
  ∀ i < 5, ∀ j < 5,
    compatible i (level m (col u i)) (sym u i) j (2*col v j+1) (sym v j) = true
structure GraphTable where
  n : Nat
  vertices : Nat
  entries : Nat
  index : Nat
  lookup : Nat
namespace GraphTable
variable (G : GraphTable)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def get (i : Nat) := vertex G.vertices i
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def fetch (j : Nat) :=
  let k := (G.index >>> (9*j)) % 512
  (G.entries >>> (G.n*k)) &&& (2^G.n-1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def raw (r c s : Nat) := G.fetch (25*r+5*c+s)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def mask (r c s : Nat) := G.fetch (125+55*r+5*c+s)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def union (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => union f n ||| f n
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem union_mem {i n j : Nat} {f : Nat → Nat} (b : i < n)
    (h : (f i).testBit j = true) : (union f n).testBit j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [union,Nat.testBit_or,Bool.or_eq_true]
    by_cases eq : i = n
    · subst i; exact Or.inr h
    exact Or.inl (ih (by omega))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def accept (i p s j : Nat) :=
  union (fun q => union (fun t =>
    if compatible i p s j (2*q+1) t then G.raw j q t else 0) 5) 5
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def expected (i p s : Nat) :=
  G.accept i p s 0 &&& G.accept i p s 1 &&& G.accept i p s 2 &&&
  G.accept i p s 3 &&& G.accept i p s 4
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def checkRows : Bool :=
  (List.range G.n).all fun j => (List.range 5).all fun r =>
    let v := G.get j
    decide (col v r < 5) && decide (sym v r < 5) && (G.raw r (col v r) (sym v r)).testBit j
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def checkMasks : Bool :=
  (List.range 5).all fun i => (List.range 11).all fun p =>
    (List.range 5).all fun s => G.mask i p s == G.expected i p s
structure Sound : Prop where
  rows : G.checkRows = true
  masks : G.checkMasks = true
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def slice (m v i : Nat) := G.mask i (level m (col v i)) (sym v i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def adj (m u : Nat) :=
  let v := G.get u
  G.slice m v 0 &&& G.slice m v 1 &&& G.slice m v 2 &&&
  G.slice m v 3 &&& G.slice m v 4
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def lower (u : Nat) := G.adj localMap u &&& (2^u-1)
variable {G}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def ValidMap (m : Nat) : Prop := ∀ k < 5, level m k < 11
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem local_valid : ValidMap localMap := by
  intro k hk
  have t : ∀ k : Fin 5, level localMap k.val < 11 := by decide
  exact t ⟨k,hk⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Sound.adjBit (a : G.Sound) {m x y : Nat}
    (vm : ValidMap m) (hx : x < G.n) (hy : y < G.n)
    (h : Related (G.get x) (G.get y) m) : (G.adj m x).testBit y = true := by
  have rows := a.rows
  have masks := a.masks
  simp only [checkRows,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq] at rows
  simp only [checkMasks,List.all_eq_true,List.mem_range,beq_iff_eq] at masks
  have step (i : Nat) (hi : i < 5) : (G.slice m (G.get x) i).testBit y = true := by
    have acc (j : Nat) (hj : j < 5) :
        (G.accept i (level m (col (G.get x) i)) (sym (G.get x) i) j).testBit y = true := by
      obtain ⟨⟨hc,hs⟩,hr⟩ := rows y hy j hj
      unfold accept
      apply union_mem hc
      apply union_mem hs
      rw [if_pos (h i hi j hj)]
      exact hr
    unfold slice
    rw [masks _ hi _ (vm _ (rows x hx i hi).1.1) _ (rows x hx i hi).1.2]
    simp only [expected,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨⟨⟨acc 0 (by decide),acc 1 (by decide)⟩,acc 2 (by decide)⟩,
      acc 3 (by decide)⟩,acc 4 (by decide)⟩
  simp only [adj,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨⟨⟨step 0 (by decide),step 1 (by decide)⟩,step 2 (by decide)⟩,
    step 3 (by decide)⟩,step 4 (by decide)⟩
variable (G)
structure Clique (L : List Nat) : Prop where
  descending : L.Pairwise (· > ·)
  bounds : ∀ i ∈ L, i < G.n
  edges : ∀ i ∈ L, ∀ j ∈ L, Related (G.get i) (G.get j) localMap
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def initial := 2^G.n-1
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def firstList (n : Nat) := (List.range n).take 180 ++ ((List.range n).drop 180).reverse
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def allCliques : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => Low.start G.lookup G.n G.lower (firstList G.n) G.initial k
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def common (m : Nat) : List Nat → Nat
  | [] => G.initial
  | x::xs => G.adj m x &&& common m xs
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def extend (m d : Nat) (L : List Nat) : List (List Nat) :=
  Low.visit G.lookup G.n G.lower d (G.common m L)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def pairs (m d : Nat) (L : List (List Nat)) :=
  L.flatMap fun xs => (G.extend m d xs).map fun ys => (xs,ys)
variable {G}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem initial_lt : G.initial < 2^G.n := by
  have p : 0 < 2^G.n := Nat.pow_pos (by decide)
  unfold initial; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem common_lt (m : Nat) (xs : List Nat) : G.common m xs < 2^G.n := by
  induction xs with
  | nil => exact initial_lt
  | cons x xs ih => rw [common]; exact Nat.lt_of_le_of_lt Nat.and_le_right ih
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Clique.visit {L : List Nat} {d M : Nat} (q : G.Clique L)
    (a : G.Sound) (hd : L.length = d) (b : M < 2^G.n)
    (bit : ∀ i ∈ L, M.testBit i = true) :
    L ∈ Low.visit G.lookup G.n G.lower d M := by
  subst d
  apply Low.mem_visit b L q.descending bit
  intro i hi j hj lt
  rw [lower,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact ⟨a.adjBit local_valid (q.bounds _ hi) (q.bounds _ hj) (q.edges i hi j hj),lt⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Clique.all {L : List Nat} {d : Nat} (q : G.Clique L)
    (a : G.Sound) (hd : L.length = d) : L ∈ G.allCliques d := by
  have v : L ∈ Low.visit G.lookup G.n G.lower d G.initial := by
    apply q.visit a hd initial_lt
    intro i hi
    rw [initial,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact q.bounds i hi
  cases d with
  | zero => exact v
  | succ k =>
    rw [Low.visit] at v
    obtain ⟨i,hi,hL⟩ := List.mem_flatMap.mp v
    have found : i ∈ firstList G.n := by
      rw [Low.mem_scan _ (initial_lt (G:=G)), initial,Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq] at hi
      rw [firstList,List.mem_append,List.mem_reverse, ← List.mem_append,
        List.take_append_drop,List.mem_range]
      exact hi
    rw [allCliques,Low.start]
    exact List.mem_flatMap.mpr ⟨i,found,hL⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Clique.pair {L R : List Nat} {m d : Nat} (q : G.Clique L) (r : G.Clique R)
    (a : G.Sound) (hd : R.length = d) (vm : ValidMap m)
    (h : ∀ i ∈ L, ∀ j ∈ R, Related (G.get i) (G.get j) m)
    {T : List (List Nat)} (ht : L ∈ T) : (L,R) ∈ G.pairs m d T := by
  refine List.mem_flatMap.mpr ⟨L,ht,List.mem_map.mpr ⟨R,?_,rfl⟩⟩
  apply r.visit a hd (common_lt _ _)
  intro j hj
  have step (S : List Nat) (hs : ∀ i ∈ S, i ∈ L) : (G.common m S).testBit j = true := by
    induction S with
    | nil =>
      rw [common,initial,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact r.bounds j hj
    | cons i S ih =>
      rw [common,Nat.testBit_and,Bool.and_eq_true]
      have hi := hs i (by simp)
      exact ⟨a.adjBit vm (q.bounds i hi) (r.bounds j hj) (h i hi j hj),
        ih (fun k hk => hs k (List.mem_cons_of_mem _ hk))⟩
  exact step L (fun _ h' => h')
end GraphTable
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def ups (x : Nat) : Nat :=
  union (fun i => union (fun j =>
    if i < j ∧ coord x i < coord x j then 2^(5*i+j) else 0) 5) 5
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def enumerate (P S : List Nat) : List Nat :=
  S.flatMap fun s => P.filterMap fun p =>
    if (ups p &&& ups s) = ups p then some (p+32768*s) else none
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def digits (w : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x + 2^w * digits w xs
structure Lists where
  triples : List (List Nat)
  quads : List (List Nat)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
abbrev Rect := (Fin 6) × (Fin 6) × (Fin 6) × (Fin 6)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def rectCol (M : Nat) (h : (Fin 6)) (i : (Fin 7)) := (M >>> (6*(7*h.val+i.val))) % 8
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def rect (M : Nat) (r : Rect) :=
  let a := r.1
  let b := r.2.1
  let c := r.2.2.1
  let d := r.2.2.2
  decide (a ≠ b) && decide (a ≠ c) &&
  (List.finRange 7).all fun i =>
    let x := rectCol M a i
    let y := rectCol M b i
    let z := rectCol M c i
    let w := rectCol M d i
    ((x == y) && (z == w)) || ((x == z) && (y == w))
def perm5 : List Nat := [668,4252,1116,8284,5148,8732,724,4308,1620,12372,5652,12820,1228,8396,1676,12428,9740,13324,5316,8900,5764,12932,9796,13380,675,4259,1123,8291,5155,8739,787,4371,2131,16467,6163,16915,1291,8459,2187,16523,10251,17419,5379,8963,6275,17027,10307,17475,738,4322,1634,12386,5666,12834,794,4378,2138,16474,6170,16922,1802,12554,2250,16586,14346,17930,5890,13058,6338,17090,14402,17986,1249,8417,1697,12449,9761,13345,1305,8473,2201,16537,10265,17433,1809,12561,2257,16593,14353,17937,9985,13569,10433,17601,14465,18049,5344,8928,5792,12960,9824,13408,5400,8984,6296,17048,10328,17496,5904,13072,6352,17104,14416,18000,9992,13576,10440,17608,14472,18056]
end J.Cut.Ordered.Two.Local

namespace J.Cut.Ordered.Two.Local
open J.Cut.Graph GraphTable
def Verified (G : GraphTable) (L : List Nat) (T Q : List (List Nat)) : Prop :=
  L.flatMap (fun i =>
    (Low.visit G.lookup G.n G.lower 2 (G.initial &&& G.lower i)).map (i :: ·)) = T ∧
  T.flatMap (Low.grow G.lookup G.n G.lower G.initial) = Q
variable {G : GraphTable} {L R : List Nat} {T Q U V : List (List Nat)}
theorem Verified.pair (h : Verified G L T Q) (j : Verified G R U V) :
    Verified G (L ++ R) (T ++ U) (Q ++ V) := by
  unfold Verified at *
  simp only [List.flatMap_append,h.1,h.2,j.1,j.2,and_self]
theorem Verified.three (h : Verified G L T Q)
    (e : firstList G.n = L) : G.allCliques 3 = T := by
  change Low.start G.lookup G.n G.lower (firstList G.n) G.initial 2 = T
  rw [e]
  exact h.1
theorem Verified.four (h : Verified G L T Q) (e : G.allCliques 3 = T) :
    G.allCliques 4 = Q := by
  change Low.start G.lookup G.n G.lower (firstList G.n) G.initial (2+1) = Q
  rw [Low.start_succ,show Low.start G.lookup G.n G.lower (firstList G.n) G.initial 2 = T from e]
  exact h.2
end J.Cut.Ordered.Two.Local

namespace J.Cut.Ordered.Two.Local
def bitsTable : Nat := 0x94c00031a929c00000000018d8e244a817f00000fc00000000000006373a79c4c0004a91068bfc00000000001fc0000000ad800000000000000000006380001d4000071400000004f04aa000083866630000000005d400016b8000a6c08000000003300000000570eae000000000075800000000000000000000000612639000000094075126100003be7151300000b4e00000009e48cc4ab000000000020f0000cd00003011938000cd00002880bac0000000000b6000000000014dc0000811e380000000000000664a34000000000099015d0001d600000000a28000ac80000000eb40000001b70000000000000000000000000000000000000000c2800063a00000000000000001284000752000130c000000000078096c716000098400000000016a058e0000000000b3e27a000119c0004ac0dd800000000014f8000d982100d000000003350000000a943022a18ca0dba00000019a400000000014440002ec0c5800000000000000000002d90000000808000000000000053800000000000822f90f2050c000000000025e000000000027e19a000146c00000000000003ca000000132400015e00000000007590000000000000000051800000000015943a200012700000003ae00000001840000000dbc976000000000021c0000000000000000000000000000022b0000d3200020f000000000030d800000030b000000089663b0588000e36000000000000000029080000004a2000000065e75324e00000004c4000000000000036c80005041e100012dcd2a71700000000002622ee000000000035f80000005a90000b209a80003b38000000000000168000027b01b800000046800000000004ad2c986f04cc00000000000000000000a800000000001b34b002110d60684bc000020a80000003360000000000000000152c0f030300015100003292bd1b7800000004d000000066a0000000000000000000000051200000000002ed22086300000000000000000000000000000000000000002fe2da00000000000002409014dc80001b00000d8600000000006a2539000000007c000316800000008300017cc0003c93250a1c000000000000000000031184c000000032a8000000000191050000019b000000000051c35d000012a0000000000b5a0000000798ab800000000000004ca000000000015f12b8000000000000000048075a00000000000001fe800000000007400005981470000000b8e0002d900000005660278748cea000000093c9b000000000000003af1c50000ba6000000030c00000000000000003703a492f0000000000000081e000000043c0000001dd000000000008a8000000000000000000000000000000dc000244115c0000000001a68000000000107c0000000000000a1200000018700000000000000d0630c09300001e4000000113000063c1a202c80000001fa9c701ac0000f58000000000000000014000039d148800000000000000004a338780000000000000cc0a667540001274b4800033280000004c52b080000000000000000b380000001b680000000000a0c2781e200000000004b80001a5800071800000004fe0000000000000263000177400000000000000000000001b0007600000000000005aa00000000002c90001354ba00002061da000000000000001de00000000000005a1000000000027c00000e00000000000000000469000000000000000000000004ae00016508d81bd045899c9de0000000000000000030800000000027000000002a11e0000006000008f80000006ce392160420a21200006b40001a200017844360000001058000000000000000033700000000000000000000000000000000000054c00001e44e63040000000962545000000000032a26795ec0006df0000000ce0000282026cb2e000000000000066b21880008de000000000004000037580003800000000000000513000000011c000000000086c2ee00011084d418d000000000000000000009e400005480000000001d100000000000000000000000000000000000000006000002db0aa8000000000000000000000007112080004060001b940000000000d840000000001b102ee00000000000c80000000d488e853a000000000000000000fc3ea00015c98b800000000000007dc08400000000005f400000000003ca0b2192c9c628800000000000000000000000000000000000000000018900001310000000000000000195854800010480005a600012e0c8c786141000000000019c00000000000001250000c2e51d36a9aec066000000025887a000000000000000000016b870c00000000002441e73859574000000000000000000008d80000004cb216800000000006f000056a1600000960da200021480000000000000000e4e00018c890404a75b0000000b0800000000000000000000ff82100000000000b8200000003a442a0000b88b340001480000000000000000172000000000016cc360000000000000056700001400001d300019d87b80001b3800034a250399936429c00000000000000003450000de03b03518e2cbc80000001750000000395800043c0c400000005ea00038100000000000000000d5e3710001d280004bd00000000000000000000832000000104000000018e800000011000000000000000000eec00000000000000000001228458000000000000038a00030500000000000e50000472000014800000000000581bc000000000122467445800000000000003af800000069b00000000000000000000000420000000045000000000000000000001428000000000000000061d024800000000000000000000001899a1000030d000049c00000030783cc1f60002c4000000044d000000000063d2b80d140000b32fd80000000000000fd800071d000035c00000000007b00000000000000024000000000000000000002840000000001ceca9e5230000000000000000000000000000000000004a40001c400f8000000000000000000000004ec33117414d032c7551d5000060e49e0ee96948c800000019980000000000000a304c600015880000000000000000000000000096800016296740000003650000a906db0000000000000201000000028409684f40001e300000000000000e780001804b908600000006970000000892719000000065a0000000a00d2600000000009a400000000000002640000000afc5de00000000ec000000000000000000000000000000be8000dc46c11a780f0000000000000000000000000001265ab2ad000000000011f00000002ca2e28000ce64d60001744000000000103400076900000000d80000000000a0e00034083c000000006a000013c0000000000a625a20000000b3400009d000000027d00000000000390000000b9c0000768000000000000000000046a2768000000000017000020600010c800000000000000004e24af0000000cdc59500011b403c1be000023086826800013c0000000000000000000000000000000000ba81888e40000f980007d8000000138400000000000000002a21688f0400000030a80c48760001c2048000000000000005666cf0001c940465820000418b7e21300000000001ae00000007b41a30a60000ddc5e200008705e600035680000004170000000000000000000038600011b800000033800000000000001130000000000000000000000007c80000000000000000000000008000000054d000000000007a00009d03283052310000a2c00000012c8000546000000000000005f000088e32b348934000057c03a00000006e0000000012200000019c4000000035141400009c29796600000002e6000000000008080004de66c00e10c800000000011c07d400000000008720001588084b7a0001ec1bb05e2000000070400000000000000000000000000324514000000088a000000023c00000000000004da0001f410dcb762ef000000032044300009acb7218e2db80000000000000000000000000000000000000013cc0000000da02a800000000000000000000000e8c0000001e88000000000000000000000014b80000000000000000000000247000000000000000009ea18100000000002dc0000558000000000000036c00000000001580002c70000000000000038c00048319f800000040700000000006e61ce8000000000000000000036237e80000000002b5800074a6c500005e0000000000000000000022e81947a6000000000000035300011d400053b1ac0000000000066000000000002a000000004000007d80000000000ae800062f000000053200000000000000003a18fbc00008500000000000000b580000005f50eb800000000000000000003cb37b859400064c00013909202890000000000000000000000000023d0000000000000000000000033d000000000000000009ee000000000030662500000000001321f00000000000000000000000000000005bc6570000a9400000000008282b00000000b5000000000009740003240000f100001421b58000000000000000037019d2a000000000002f78000000000000092c000000229986015c51e24c9b580006bc3b200d0b200000d4800000009700010f80000001ae8000000000329000000000012a00001ca5af0000e1c0000001db800090a000000048c6821e839b9c3000055e00000000000000000000812000000000000000026e847000000000000000004cc28090b8dd0000000000073e0000a9037c0000000000ad800016100000000002590001b4800000000010a8000000000000000000000000006c80003501ca0dfe0000000c68000242303809800075c00000000000000001614ada0000000000000000000000074e0000000000d8e3ff000042400000000000002f40002ab970800000006880000000ea275085800000000005c80002ce1c08000000149355000000000000000008be00034700000ce5c900c80007aa00000000000005b400006c40000000000000000000000000000056800000006aa05100000000001d437a00008ee6770000f740000000000da0a7a00024b06986b42511da1cd00004da27f053c0000000000000000000000000019c0003539a2c0000000001bc40003b10001a9000038c0ff97940ac0001c780000005d532180000000001011cb0084000000087c0000c52f400003f00000000bd800000002c9c0c000000147800000000000000005780000001ac00003721c90000c6274b00000000004be00000000000000000000536000000000000000000010680000002ec00000004112bb00000000003230c780000000000000e8a11100000007e20003308000000000000000010e3bc000000000000000000000000000000000000000102891800011721280002da00039780000000000000718000000022982cbee00000000003b2000000072c0000001a588e800000000000a8000000000000000000011100300000702958000000000000000079a48a0000cecdf245906400002ce00000000000000002f59d80c9c000000000000069c00000009cc00000000009240000fd80005160000000000000421000000000000000008a40000000000000000000116800000000017c800000050b0000000000000000000000000000000008f861e0000128000000000000000000002e000000000000000000000003830c50000685000000000030e00000000001280000000cf800000018400000f405c83f00000001491624000000000000000044e00000000000001be00009f263e00015c400034600000000000b400017f0000000000000030a0000000000c4e3f7000000000071e00000000000d8000000000000015f80002681ed11880007c40000000000000000300804c0000000000000000000000000000000035980000000a20000000000000000000000073c00015400005241ba800000000000000005c00001ca8000cb20000000000000000000000054e00000000000004a531a000000071117e81f40000003a7000041800000000002b4000000000000000000009dc0003320000ba45ac535000065c0007560000eac0000000000c2000049f26087784be5a60001194000000000000064c6672878000000000000000078c00000014640004c7000000028856300000006da00000000000000000000000000000000000000000000012d40000000000b1800059e000000037400014f1b2c33e0000001524a846dc00000000000000c50000000000000100c0000000000000be228500004b800013e00000000001e400000000000000000000000000000074049a00000003040004ba000043400000000000008aa69820e8000c34000000112816071a0000000a400000000cb89360000000000db02810001a500000002ed8000d7c000000134cecc000000000006c0000000000b24265000000000000000015fc3565df20a000000000000001dc0000002bc800013200000000000000000000000880000000000000000000005f80000002401b8c6be6c20000d4000003d316000000000032480000000003110000ca8000190800000000035c82500005ac000156c00000000000004ac00000008fc0000001fe00001ce2cb0001718b6200002719d00004d700000007125d200000000000003a4000000040e000000077276a08a000000000000001b490e000000000000000000014200000000001a0824a0f100000006860001fa03543d4000000027ce720000000000e1c00000014c80005a33320000ac0000000166c00000000004ec000000000000000027e0000000000000000000000003a0000000000000000173c81600000003b800000000000000000000000000000000000000000046b04513b800000003000009be0001df80bc23c000391841000000000008680000000000000000000000000000000000009c80004b0000000099c00000019bca06596000000086046e000007cdd41bf000000000008d00010d400026900000000004f10540000742000000000000000000000002a800000000001c2000000000000000000005d800006300011cc00000000007d05700000000fb400000000000002c64e20000000000000000000000000000000000002a31040b484b63c200000000000001249858da803200010f00000000000e14000121385000000000008d000085800006e8ad00006d0214000000072618c0090000583000000000010700017000002140b8000000000000000000001af00000000000000000f6c6cc1a439905340000003449bbcd445e30000000e5421d0000bd0e020000001ab800000000000000004180000000638000000000000000000000004880000000710c120000e488e005000000500000003390000000ebc0000000000000000000089c00000000000000000000240000000000189000000000030703e8b0e0000000000ade0002fd000000000000000000000000000044000000000000000054e0000000000000000000000007b000000000027517386547523060ee118c000000000145c00000000000000004b31620000d92547000000080200009600000000000e702fc216000000112000032c0001a480004d1000000000057d00001d400000000000002f86e11a700000000000000248ab200011e8000b88672000000000000000001ac00050634000001a609d00014c000059909c800000000000017341d800000000009d8000016840843000000009c000066d0000074000433000000000000000000002e84710f90fac00000000000005a000030a10e87060000000ac800002200016f80000000000f642966ed0000bc8d5800000000000001c211b0000000000112800000000007c00000000000078000000000000064c8c2515000000000000005e9118d20000039800000009000000000d20002970000b9600008009b80360000000fa400043815816f07ae2f000000000000000000644000444000000000026c1f396e800018f00016e0b6c0000000000000000000000036600000000000000001e8000000000014b000000000024680000004f4000000000000000006d40000ab2c6800000000019f00000000001ce000000000037e0000ad43a4000000000000022e0f4800000000000006ae00006580000a600000000000000000000a600000003a100000000000b500003ac0000000000dec000000123c00000000000008f20000000000cf200000013d800018200000007be00000000000002dd0000000000157000000000000000000006d400000006dca7e0002f7000000000022902b49300003b1963c35000000000006b800032880004a60e4000000076c4840000d00e6c000000000000040800000009b80000000000a006e70000e782a200000000000000000000000000000000000000036334f9bf8000000303000000000000015b00000000000e980006c600000000001792ab00001a000027480000000001c00000d520000001178d1a06600c0f50000000000000000000000000000003540000000de6476000000000053c24a8d6476600027e80000000000000334d4c00000000000000000ff015471c00032100004020410000000bce1f700000000b000014700000002bb000000072263000000000000000000a680000000000000bae0002ba8000c8a0000001d100003f033000000000860000000000000000000040800021205b0e5c00000000000885f600007600000001a50000000000000000044200029500000003cc0001be018e1660000000bd464d00000000004e500012443f428a0000000000000000000000000011600005f0000000000000000000011ec00000000000000b60000000000e0a000000000000000000019ec00000005c000052200000000000000001bd93e0000000000000000000000006100006260000000000000000000057c1331180f8400000030000000000000000000d64000000000000000000000006e80000000b7c72865800000000002a60000000c6600017e0000e9a20b000056400000000000000002d50000000000000000000098025e000000000032528700000003c500000000001430000db00000000000000000000000000000000000006e453a19e00015040000000c4800000000000017c00000000000000000000000000000024c0000000000000000115083861900002bc00051f00012680006d70000000bb46bd0001d94000035000164400000000006a88260000000000af0098000000000043f000000000000023f8d780000003158000c90000310994c64000035c000000000000009540000001fd83980005b002680000003880000000e8e0000000ee0226000000121800000000000000001240000d087e61e90001ce000070d0000000cc655f00000000000000000000000000000000000000000010280000000000000000000000000011200002f937877c11d3910000000000000000000000000000000004cd000140800042f0001ba400000000000000000000538e80000000000054c0000e0000000000000000000000002b700000000001620000000000000000000040e25a00000004906d30000000000000384800023242b06e000084e00018b800000000000000002de00000000000000000000d94e620003441a840007290001c00000000000000000031b00000000002430001820390027004800000075d0000000000000000000008e0001888000c1a58600015b8bf20000000000000000000000000000000000000000001730ea03b600000000000000001619b20000400095800039a10a0000000000000000000000000000005ec69a00000015604785c3000000000000033f834800000009c00000000eb00013ac058217000000000000000000000001730f880000002cf3098e08000000000000000014a0001aac00000011a800044800007b800001c000000118000000005e1a3c0e400000001a0a5a5ca07f80680000001578f5800000000000000000001f300000005b500000000001b2000000079e00014a800091800000000000000002c6000067a0001cd8000df656900000008b60000000d5819405200000000000003a080002d21d50001bd400000000011e000067800000000003de0000000000000000000000036900014f8bda000228925cec41a70000d6cca02520000ed400073500000000004db00013fc00015000000000000000000000d3c000302800000000000000000000002aa833c9d00001bf9aa000068c00b800000000000000000006f200000009283b227e00000006a500000003fa38d32088000005e6000015c51a0000000e4000000000000000005d62ba191000000032f8000000000000080c84672d000010c0000001a4800000022029480000000c600017a400000000007e400000000000004562f700000000000000000168000704000000000000005b8a400000001bd000000000000000000000000000af445e0002ff80000006b100000000003730000e4c00000000018c85f674c000000000000000000000004bf0000000a1a000000000000000000000000000000000a700000000c400000000000000000000000000000000041b00000000000000001764000000000000000041200015dc00000000000008fc000315191cc4031f35b80000000001fd00000980000001d1800011200000000000000000fc800000000019880000000000000000000000000000000000002200bc3bd39080000000000000000000000000000000000005300000000000000000000000000000000000000008180002470000000e1011806d909862c00000005b80000000001cc0d0e000000000000000000000000001c70040000000000000011862060c00017e00000000000000000000172876800000016100002541cc00000000000000000d3000023b0000000cfc00009b800000002b00000000000000f80000c24000000000000000011a088c1ec00d000000017607100014b01fc00015700000000001f280000000000000f3852848b0000000b1633c1cd1be800045a00003240000003a005a00000000000000000000000000000000000017b08a0761000193c0000000000000000000000000000069d30200000000002aa139c6fc00000b0000000000000124c9f600000007f0c800000000a300000000000000ae600032f000000042200000006900002940000000000000000000022a0000000000000000000016c0001bc800000000000008b8bfc00000000000000000000be8000000000000000050c0000000000000000000030e00000000000000000000000000000000000000000000011f4c5261f35b00007f204b0000000000000000000000000000000000000000000174e400000000000000000052800000000000000000000000001c1c1b431500000000006860000000000000003800000030f00000000000001720000582129000000000000000019f426c00000000003de61100000004660f500002e80000fd15680007c80000000a4c00058a1cc800000000039f8000000000000000000044f00000000000000000000c060002a98df402a00000013e800063f000000000057232e8000000347293800000000000000000000b51bc00000005fd000000000000000000000000000000618000000000000000000000018a0d6a3f80000000000000000000000071f000000014800000000000000d9000000000000000300000000001718b0000000000004d40001ee00008c80000001560f8c0000001cc0000e7c00000000000000000001808aa4014000000000000032e0000a4c00000000006ee000000000000000000000000000000001ad000000000000000000a3000000000000000280005c40000000000000000155800072e73d00000000005510000000cb65250000dd8000000000000000000000000000000000020b840000001550e5800000000019680000000000000000000001800055200000000000000000010aa00000000008000000000
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
def tab0 : GraphTable := ⟨706,0x68811a05a20388168811305a2028c16880d405a20270168811909a20384268810b09a2018c26880cc09a20170268811829a20380a68810329a2008ca6880c429a20070a6881110da20284368810a0da20188368808c0da2015036881102da20280b6881022da20088b6880842da20050b6881084da2018136881014da2008536880444da2003136880d111a2026446880ca11a20168468808b11a2014c46880d031a20260c6880c231a20068c68808331a2004cc6880c851a2016146880c151a20065468804351a2002d468808871a20141c68808171a20045c68804271a20029c4c80e20532028c14c809c0532038424c80630932017024c80e02932008ca4c801c2932028434c80620d32015034c80a02d320088b4c80142d32018134c80214d32003134c80991132016844c805311320260c4c801a3132004cc4c80585132006544c800b51320141c4c801171320029c65011305940350165009c0594042c26500cc09940170265010329940310a65001c29940428365008c0d94015036501022d940210b6500142d94040536500444d94003136500ca1194022c465005311940308c6500833194004cc6500c15194010d465000b51940205c65004271940029c2d00a304b4027012d006308b4017022d002328b40070a2d00620cb4015032d00222cb40050b2d00214cb4003132d005a10b4014c42d001a30b4004cc2d001950b4002d42d001170b40029c4580d40516027014580cc0916017024580c429160070a45808c0d16015034580842d160050b4580444d160031345808b1116014c44580833116004cc4580435116002d445804271160029c29809c04a60170229801c28a6015032980142ca60031329805310a6004cc29800b50a60029c68111845a04381168111065a0428196810d085a04262168111829a04380a68110869a04181a68110169a04085a6810c889a0416226810c189a0406626811102da04280b6811084da0418136811014da0408536810888da0414236810818da0404636810428da0402a36810d031a04260c6810c851a0416146810c151a04065468108871a04141c68108171a04045c68104271a04029c4c10e04530428194c109885304380a4c106069304085a4c10588930406624c10a02d30418134c10214d30414234c10118d30402a34c10983130416144c101951304141c4c101171304029c6111034584431116111026584421196110c28584420e161110329844310a61110169844111a61100c6984430626110438984402e26111022d844210b6111014d844111361100c4d84420636110428d84402a36110c23184420cc6110c15184410d461100b51844205c61104271844029c0d10234434407110d10226434405190d101a8434404e10d102328344070a0d102168344031a0d10198834402e20d10222c344050b0d10214c34403130d10118c34402a30d101a3034404cc0d10195034402d40d101170344029c4190c445064211941908385064310a41904469064031a4190438906402e24190842d064111341900c4d06410a341900a8d06420cc4190435106402d441904271064029c09901c44264051909901384264070a09900c6826402e20990142c264031309900a8c26404cc09900b50264029c64211065908342164209885908421a6421016990832226420588990830626420198990842136421014d90822236420508d90820636420118d90810a364200a8d90832146420c151908221c64205071908205c64201171908109c64200a70b0828192c209884b08181a2c202168b0816222c201988b0818132c20214cb0814232c20118cb0802a32c205850b0806542c205070b08045c2c200a71828409960a0c28582820e160a10169828306260a0438982802e260a1014d828206360a0428d82802a360a0c151828205c60a04271828029c0ca0226432806a10ca01384328085a0ca0198832802e20ca0214c32804630ca00a8c32806540ca01170328029c21a0846486820e121a04468868031a21a0438886802e221a0444c868031321a0428c86802a321a0435086802d421a04270868029c05a0146416804e105a00c6816802e205a00c4c16802a305a00b50168029c4430d08510c26214430c88910c16224430c18910c06624430888d10c14234430818d10c04634430428d10c02a34430887110c141c4430817110c045c4430427110c029c28309884a0c162228301988a0c14232830118ca0c02a328305070a0c045c28300a7102c30a140b0838502c306240b0438902c02e240b0818d02c10a340b00a8d02c205c40b0427102c029c08b01a8422c04e108b0198822c02e208b0118c22c02a308b0117022c029c2130838484c10e221300b8884c10a321300a8c84c109c21300a7014c04e105300b8814c02a305300a71a00c60a6802e029a00c40b6802a02da00c2136802604da00c0536802214da00b40c68029831a00b21468025851a00b05468021951a00a21c68025071a00a05c68021171a00909c68020a71300b80a4c02a02d30098134c02214d300a60c4c02585130086544c025071300845c4c020a71840c0ca6102c429840c08b6102842d840c0536102444d84083136102c231840a0cc6102c15184090d461020b51840a05c61024271840829c0d022328340870a0d02222c340850b0d02214c34083130d021a3034084cc0d02195034082d40d021170340829c4182c429060a10b4182444d06083134182833106090d441820b51060909c41820a70260870a0982142c26083130982133026082d409820a71808c05a6022c189808c0536022818d80890a360220a8d808b05460228171808909c60220a70308885a0c22198830888530c22118c30882a30c221950308845c0c220a70068831a01a20b88068831301a20a8c06882d401a20a7100cb0624032818d00c90a340320a8d00ca05c4032427100c829c0832198820c846308320a8c20c845c08320a7004c82e201320a8c04c829c6405102d90142136405014d901340c64049831901321464045851901305464041951901221c64045071901205c64041171901109c64040a70b01280b2c04604cb0108532c049830b0116142c041950b01141c2c041170b01029c6085022d82140536084c23182120cc6084c15182110d460840b51821205c60844271821029c0c84222c32108530c841a3032104cc0c84195032102d40c841170321029c2184842c861111321840c4c86120cc2184435086102d421844270861029c0584142c16103130584133016102d405840a7180540536014c151805205c60144271805029c0c14214c30506540c141170305029c01940c4c06502d401940a7080d20632034428c80d02a32034817080d109c20340a7010d046304340a8c10d045c04340a7002d02a300b40a71101b40c44069831101b21444065851101b05444061951101a21c44065071101a05c44061171101909c44060a70a01a60c28065850a01865428065070a01845c28060a71021b08c40868331021b0544086435102182d440868171021909c40860a70221868c08861330221865408860b50221845c08860a70841a0cc2106435084182d421064270841829c0506133014182d405060a71005b05440168171005909c40160a70205865408161170205829c01160b50045829c20268170809909c20260a70109845c04260a70029829c,0x28a28a28a000000125b600092490002aa8015fc03f0a2a0a800004ce00a28280028a28013380db098600059804880920b302a15fc0fc2f8fcf9d54000e05400a807071405050e39b80070300c0e0c4227192bffebffffbfffebaea8a28a28a000da592c36d249203eaa81575c7fbaeaaa02a003d863ae4a0a0ebaa280f633fdb7581807e31b223690fccfa1575dfe36ffdfff55401b1d283aa0d9f711c9d1bfff500d8e83a1b3d8ccdfe2aef8dfefe7f7f0c30000000000024800000db000000f0002a000180c30000000090000c30000030c00024000900dd00001e006c00d803c03c2a00060500a061980001006000c0080418060610213d40363a0e86cf63337fd403141433449fffaebaea8ebaa280186834bedb4da40ce3a045152dffeabaa3aa014a2bfe4e4e4ffaeba05297ffff5d1d02a95f333ed8555ff04514b6127fcaffd754095f393ee84bff99edf89fffd504af93e897fcee4fe08a584fe5e3f3ffc30c30030c0003c920900fb6c3600330c3aa280a4ff00c00c00f0820ff030303fc30c3c210f24fd74740aa57cccfb61557ffaa2829724ea2bfe18019078c0f30c869e67b7f935ff5412be4fa25ff3b93ff5415c9d17e6cffc0000000000000e00000038000000c0000c0000803f00000000380003f000000fc0000e00038038000018001c003803000c0c000201803020478600641e303cc321a799edfe4d7980120b02c2429cef25780106061099b97fffaffaebfebae80000000ff7dbed8000000000000ffeefbafba00000ffdbdbd80000000000000ff7d7d00007eee00000000000000000000001fdf74007ef60000001f700000003fdd003f60000078000000000000000000fffc3fc30ff0c30fe793c93fdf6fb600000fbaea003ff33cc3cc3eb4d3ff6f6f6000000fad68003fdf5f40001fbb800000000fbae801ed800007e798769fbd8003b407dc0007600ff7400fd800001e00001f7407b0001c003ffc0fc003f00003f1c0e00fc703803cc303cc30348ffccf30f30fad34ffdbdbd8000003eb5a000f65858754a7eee000eaa803cc30d27b600d41f9e61da7ef6000ed01f70001d8037986d3f600da07806c079869ec0687030aebaebaebffffff00000003fffffff0000000000002babeaffffc00003fffffff00000000000003fffffe0001fffc0000000000000000000000557ff801fffc0000007fe0000000fffe00ffc00001f0000000000000000000a28aaebaebaebfd25b6000db7ffffeaa8000fc007028aaabfabf4ce00fffffffe8a280133804b0dd7fffd9807fff920b302a00fc01c2f85cf9c5557ee07fffa807031ffd050e19bd5ff03ffc0e0c7e271901f8ebebffbbff514514514000000db6d800124db00000000abf000014541500003738014585800000000dce00001147e000000ddc000000000abf0001fe000002a800780ac00003c002e00007800157e003fc00000f0000157e07f8001e000028a28aaca2abac36964b01b6df6fcfaaa000c301200aa2ab2ab0f618ffffffffaea8a03d8c0d21d75f59f8c7fffda43f30e800c3048db157ee145566c7fffea83615fff2746cbd955b63ffe86c57f336b80182362bd99dbd75d54514514500ffedb6c06c934983c0002abac6035d55501503ff8e35db5858c30000ffe724007456567801fddf600f00302abad81ffe81826aaa07f1ad63003f906ef8187f846556d8fffa1b15fccdae556c7fd0c5f26c514500000000001b60000024800003f0001500038014550000006f000146c0000000001bc000002280007e001300000fc00015000e02c000e002aa80fc0b580007e003b8000fc002a07e05800fc01c07e02a070b0070383800028028a00a28a018683480c361b60ce3a00000000008822822814a2bff6f6f6ffaeba000000002494942a95fbbbed8000000000000000000001045095fbdbee80007ddec0000021144afdbe8001ee000000000000000003fd75d75535d5453fffeff6030c8648330c0228a8a4ff55d54d54fffbeff4b4b4bfc30c3eb5af240925250aa57eeefb6000000228a297b6ea001ebaa9ff7ad2f30ed69f77b01db4084512bf6fa0007b800004515edd007600fc5145140145000edb61b039248240ffcf0d5450fb3f154550553bde7bf121212fc0000ea52b8038a2829ffbdc88b803aaac0d5453eda4b03547aeaa7fdeb4bcc3b5a7ddec076d09aa9feb4ac36a9ee1b51aa9f6961a9d8d3fff5ff5d7fd75d7fffffff00000000000000000000ffddf75f75fffff0000000000000000000000000000000000000000000000000000000001fbeebff800000000000000000000000000000000000000000000000000000fff17f145fc5145fdf6fb6ff3c9e49ffffff75d5fffff77dd7dd7ffffc000000000000000000003db6b6bfffe000000000000f75d7fe00000007efbaffe00000000000000000000deebff00000000000001eebf80000000028a28a28a3ffffff6db6fff92493ffeaabfc0000000aeafabfffffffffae9e9ffebaebfc0000000fffffffffffffffff0000000000000000000155fffffd4ffabf0001ffff800003ffffffffff0007fc00000000000000000f3cf3cf3cffffffdb6dbffc00000000000000000003ffffffffffffffc0000000000000000000000000000000000000000000000000000000007ffffffe0000000000000000000000000000000000000000000000000000000000a28a28a28fc01b6db70049249c0aaac0fc007028aaabfabf6ffff28929e9ca2abad33804b0dd7fffffffecffdbfb302a00fc01c0380c1845557eff94a72ab7031ffffd0e18bd5ffffa7ebe0c7fe71901f8e0e18cbb7fc30c3cf3cf3cf3f926db6dd24db00055500abf00fc3ffffffffffffffd4585800514500dce036c1147e0099c091c126000000abf03f14e2b0007ffffffeac01503c1c2e0b0078e0157e3f29cac000f7000157ffd3d601fc0030c30c30c00000092490006db6c00155403ffc03f00c0f03f000231c0000000000000000000000679f8026700000000000003ffc0fc0000000001ffe1f8000000000000000000007ff8fc00000000000007fffe000000000000000028000a28000180d800040240020a0030c04802a8aa0aa03de78024242400a28a0f63034875d1d07fbc33306d8fcc3a00000000000000051541bc1090228d85799edd00006550de49129b15cec000000000000000000c30c30f30c3cf049269361b24d260f5550aaeb1feffffffcffcfffbed76d61635d5453ff9cff61d14141e630c441923c00c0aa287b1242a609ffff9ff6b58d54fe7da269619351954379244a6c573b0001543c4853166803cf3c30c30c30c06d924923fedb6d8fd554ffffcff8f3fc0f00f1bc61851b00001450006f001b03fe7879f98c4c00903f00f0ffcf3ecb0143861fffe3fc2d60551f8f0882402450fff9fe16053f3c421251ff9f2c29cc88900030030c00c30c00824124030c8648334d4228a8b7ffccf30f30fad34ff4b4b4bfd75d7eb5afff0000000000000000000000000000000000001f9e61da7ad2f75ed7e0000000000000000000000000000000000000000000fcf3cf3c33cf0c3edb65b27fffbfdbffdf5fffffffff330cc0cc3a9453f121212fc5145ea52bb6fd96161d529c88b927aaafff30c349a4b5757fe798769eb4bdd7b5f8000000000de61b4b4ad76be000001e61a696bae0003ffcffcf3ff3cf3ff7dbedbffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c03cf00f3cf0186c36c0e3f1ff0cf3f0cf3f2dc00cc33c33c14b2fffffffffffffffffffffc269e9e2ad7ffffffffffff0cf3cb7fffffff81867897ffffffffffffffffffff219e4bfffffffffffffe19e5fffffffffe8a28a28a3ffffff6db6fff92493ffeaabfffffffffa2a0a80fffdce3fa28283fe8a28ff739fdb798607fd98fc88f927b33eac0000000000000155fffffd4ffabfffff47d3d60003ffffffffffffffff80000000000000000f3cf3cf3cffffffdb6dbfffffffffffffffffffffffcfc3f03fff738ffcf8f8fff3cf3fdce7f6dc0000000000000000000000000000000000007fffffffffffffffff800000000000000000000000000000000000000000000000a28a28a280001b6db0004924800aaa00fff07e0000a80a8000e38000282800028a0039c036006060018c00880240330280fc01c0380c18455500fc14a02a87e3c441214e18bd407e3a0e8fcf63371900000000000000c30c3cf3cf3cf00926db6c36dffff8ffffcabffcffb0c03f03f02438e30c0f8f8c30f3c90e724d9147e0099c091c126133054abf03f14e2b3e77ffe07f1ffe3ff3f9f2e0b0a78e6150038280a070c844001501c5051cd1203fffffffffffff03ffffff8ffffffe3ffff3ffff3fe0c0f03f000231c00c1c1c0030c3008c60248679f80267037706d84cc153ffc0fc7f8fcf9c01f801c00f803c0e0c00000000007e00e0f83c1c30000007e071f1e730000030c30c00c30000124824006db0d803fcf02a8a07b00c03003000420800c0c0c0030c3010840490745050798c3110648f33352a8a1ec490a9fbf8600641e303cc321a689a5ae4d70000000000000000000000000000000003fffffff03ffc003fff8fc0fffe3f03ff3c3ff3c3ec3cff03c03c6f1863cfc1c1cf3c30dbc636c9ff9e1e7e637f77fdbfccfd7ff3cfb7ffffffe618009018c0330482822090a914e600482c0b090a108c95e0041818422265fff03f000fc0000fc703803f1c0e00f30c0f30c0d23f330cc0cc3a9453f363636fcf3cfea52bb6fd96161d529fbbbfffaaafff30c349edbff57800000000000000000000000000000000000000000000000000000000000000000000fc003ffc000703f0001c0fc00c3c00c3c1300ff3ff3ff0f7df00fcfcfc03cf3c3def0db1fffff9fff8fff1ff3ffcfcffff7f9ff3f7ee1e7fe6f873f0cf3797fffffffffd9ffb7d3f4f6f5ffffff9ffbe7e7bdffff000fc0fff03ffff038fc7fc0e3f1ff0cf3f0cf3f2dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe8a28a28a00000036db600092490002aa803ffc03f0a2a0a80000dce00a28280028a28037380db098600059804880920b302a3ffc0fc7f8fcf9d54001e05400a80f071405051e39b80070300c0e0c42271900000000000000f3cf3cf3c000000db6d8003ffff000fff00fff00fc3cfc3f0000373803cf8f800f3cf00dce036c3fffe01ffc1ffc3fe3ff0fcfff03f1fe3f3e77f800781fc03f03c1c7e1f1e78e60000000000000000000000000000000003ffffffffc000003ffff000ffffc003ffc03ffc03f0fffffff000fffc0fffffc03ffff03ffe0ff8ffff807ff07ff0ff8ffc3f3ffc0fc7f8fcf9c0000000000000000000000000000000000000000000000000000000000000c30c00000000000920000036c00000fc000a8000e030c00000002400030c00000c3000090002403740001f801b003603f00f0a80038140283866000040180030020106018184084150038280a070c84439b501c5051cd12ffffff00000000003fe00000ff800003f0003f000380ffff000000ff000fffc0003ffc003fc00fc0ff80007e007f00fc0fc03c3f000e07c0f0e1801f801c00f803c0e0c0783861c647e00e0f83c1c33dd8e6fe071f1e737ffffc0000000000000e00000038000000c0000c0000803f00000000380003f000000fc0000e00038038000018001c003803000c0c0002018030204186002406300cc120a1986c7a453980120b02c2429cef25780106061099b940000ffffffffffc01fffff007ffffc0fffc0fffc7f0000ffffff00fff0003fffc003ffc03ff03f007fff81ff80ff03f03fc3c0fff1f83f0f1e67fffeff9fff3ff7fbe7f9f9efdeffffffffffffffffffffffffffffffffff03fffffffffffff1ffffffc7ffffff3ffff3ffff7fc0ffffffffc7fffc0ffffff03ffff1fffc7fc7ffffe7ffe3ffc7fcfff3f3fffdfe7fcfdfbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd75d75d75ffffffffffffff6db6ffffffffffffffff5d5f57fffffffff5d7d7ffffffffffffffff679fffffffb77fffffffffffffffffffffffeabfffffabffffffffebffffffffc7ffffcfffffffbfffffffffffffffffff000000000000000db6d80000000000aaa00fff00fc00000000003738000000000a28a00dce036c000000166000002482cc0a8fff03f1fe3f3e7000007800002a03c1c00141478e60001c000303830089c65fffffffffffffd2492000028a280125b600049002482aa8015fc03f0490a000a804ce00491002828a28013380db045006059802408920b302a15fc0fc2f8fcf9c81500e020a0a807070845050e398540700a0c0e0c2227192bffebffffbfff1451575d75d75ff6dfffffc92db6dffffff57fffffc51555fd5fdbfffc51b5f5fffffff6ffffffc8a7e7ffffe4ddfffffffff57ffffebffffff8aabfbfe2d7fffdfff8effffbfff0affff17fffffe7ffffeafffaffffefffc000000000000001b7b6db000000003faaa15fff3fe00000000006fe3800000003aea8a1bf9cff60000007f8c0000da4ff33e95fffffaffffffe00000fc0000ea87e7c007274fffc0007e000e8fcf0337ffabffebffffbfffc30c00000000000000000036c00000fc00000000e030c00000000000030c00000c3000000002403740001f801b003603f00f0000038000283866000000180030000106018180084f501f8e83a3f3d8cdffe001c0051cc12fc5000492012480a036964b020241210faaa055d71fe14004284280f61814011113aea8a03d8cff62014141f8c1044da43f33e855d77f8dbff7fe208506c0844ea8367c2272746ffc21436044e86cf13337f8abbe37fbf9fdfc30c00000000000604824036c000003c000428a06030c00000001820830c00000c30000608424037400007801b003600f00f0428a18089281866000024180030012106018182484f500d8e83a1b3d8ccdfe850c2250cc927c01451455c51575c36df6ff0492c96cffffc55d7dff00551571570f7df006c6c6ffffffc3deffff028b8b9fff8333fff3ffffc55d77f8dbff7fe0a2ae6f831bfff37fe19fffe6ffc0abb7c1bff6ff8ffb7f8abbe37fbf9fdf0000000000000000db79bd800000003fefa1575f7fc00000000003de780000000ffaeba0f7bfffc0000007fbc0003ed8fffff1575dfe36ffdff800001bc0003ee8dff801edf9bff0000de003e9bfe0eedfe2aef8dfefe7f7ffc30c30030c00000000000fb6c3600ff3c000001ecff00c00c0000000ff030303fc30c00000f24fd74741fef7cccfb63ffffc00007b000ea7ffe18000078c0f300069e67b7e035ff5437be4fa6fff3bb7f8003c01d3f86dffc0000000000000e0000003800000000000c0000003f00000000380003f000000fc0000e00038038000000001c003800000c0c000001803000478600641e303cc321a799edfe4d7980000b02c0029cee05780006060099b14014014048501248061a0d204108848338e811454b700441121120528a0048484bfebae814a5fff0209090aa50222fb61557fc11452d849ff2be08224250212fba12fe117b7e27fc08912812fa25f8bb93f8229613f978fcfff0c30c00c300000c311893edb0d800cc301124a293fc0300300029453fc0c0c0ff0c300a52bc93f5d1d02a95f333ed8555ff11248a424ba8aff8600129e303cc095a799edf92d7fd504af93e897fcee4fe224509745e5b3ff000000000000038000000e0000000cc3030000148fc00000000e0000fc000003f000038000e00e00000154a7000e002aab03000052600c0551e18019078c0f30c869e67b7f935e600252c0b04aa73ba55e00298182a66d50001401450051450186c36c02090490cf3f045152dc004411411414b2c0090909ffffff05297ffc020a0a2ad60447ffc555ff04514b6127fcaf808228960427ffc4bf823fff89ff008a4b027fc97e1fe4fe08a584fe5e3f3c000000000000000061b0db0000000033cfc11454b70000000000052cb00000003fffffc14a5fff0000000ab58000fff1557fc11452d849ff2be00000258000fff12fe007ffe27fc00012c00ff25f83f93f8229613f978fcffffc3fc30ff0c3000000003fdf6fb60cf3f000002dfff33cc3cc000003ff6f6f6ffffff00003ffffdf5f42ad7fbbbffc555ff00000b6003fcaffe798001fbdbffc01ffddfff80ffff744bfdbfc97fefe4fe0005807e5e1f3fffc0fc003f00003f1c0e00fc70380000003cc30000ffccf30f30fad34ffdbdbdbffffffeb5affff6585800007eeefff0003ffcc30007b6ff01ff9e61da7ef6fffed7ff77fffdbff798003f6ff00ffbf81ff9801edf83f7c7fffc3fc30ff0c300186c36ffdf6fb60000004515003ff33cc3cc014b2fff6f6f600000005294003fdf5f40001fbb800000000045140012400007e798097fbd80004a07dc0000900ff7400fd800001e0000008a00480002003ffc0fc003f00003f1c0e00fc70380033cffcc300b7ffccf30f30fad34ffdbdbd8000003eb5a000f658580ab5feee000155403cc302dfb6002a1f9e61da7ef6000ed01f70001d80379812ff60025078012079817ec0147008ffffffffffffffffffffffffffffff00000fffff003ffffffffffffffffffffff000000ffffc003fffffe0001fffc00000000ffffc01ffc00007ffffffffffc003fe07fe0007f00fffe00ffc00001f00001ffe07f8001e003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000003ffff000ffffffffffffff000fffc03fffffffff00fe1fffffffffff000ff81ff8001fc03ffffffff00ff07c07e07fffffe07c7838fffffffffffffff00000003fffffff0000000000003fffffffffc00003fffffff00000000000003fffffe0001fffc00000000000000000000007ffff801fffc0000007fe0000000fffe00ffc00001f000000000000000000030c30c30fffffff6db60006db6fffeaa80000000000c0f03ffffdce005d7d7ffe8a28000000000679fffd980377f9200000000000000000000001fffe02bffa800000bfd00000007fff00ffc00003e0000000000000000000c30c30c3ffffff24927ffdb6dbfff555fffffffffc303c0ffffc8c7fd75f5fff5d75fffffffffd9e7ffe99feddfdb7ffffffffffffffffffff807ff87eaffd5fffffafebffffff1ffe3f3fcffffef7fffffffffffffffffc30c30c30ffffffc00000006db6fffc00003ffc03f00c0f03ffff000005d7d7ffc0000037380db0679fff8000377f000b302a3ffc0fc7f8fcf9c01ffe002bff000f070bf8051e3987ff800ff00e0c3c27197fffffffffffff000000000000000db6d8001b6db00000000fff000000000000003738014585800000000dce000019e7e000000ddc000000000fff0001fe0000000000780ac00003c002e000078001ffe003fc00000f00001ffe07f8001e00000000c30c30c3fc9200db00036db7d502a00fc0070000003f03f23038146d7d7d2480a133804b0001f9fa60c1377484b302a00fc01c2f85cf9c0007e1c0b5f42870303ba250e19801f8e05f28e0c1d271901f8ebebffbbff861840000514500496d800124db0000000003f00e0218140015013380145858000000004ce02401147e000000ddc00000000003f0380be28000402a0380ac00001c102e00003880157e003fc00000f0000007fc2fd000f00000000c30c30c3fc004924f0036db7c0555c0fffc7f000003f03f001c7146d7d7c51575dbfff6ff001f9f8073937725bfffffc0fff1faff5fffe0007e038b5f1577fbe3b8dfefdfc01f81c5f17fff9cffff81f8ebebffbbff0000030c30c30ff0000000000db6df0000003ffc1f800000fc0fc0000051b5f5f0000006fe71bd8007e7e00004ddc003fccfa03ffc7ebfd7fff8001f8002d7c001f8f0ee01d3f7f007e0017c03f3c70dffe07e3afaffeeffc000000000000001b7b6db0db36db63f00000fff00000000000006fe38d76d61630c0001bf9c000dd1f9ffe007f77d80fc03c00fff002ff00e1800000fc6b58c007e01bbe060fc13d5ffe3ffe8fcf7f37ff81f80be07338bf1451400000000006d8000000000000fc00000000e005154000001bc00051b00000000006f000000000001f8004c00003f00000000380b0003800aaa03f02d60001f800ee0003f000001f816003f00701f80001c2c01c0e0e000000000c00030c00482460000c06c0514800c3012000000300300186006c6c6c5012483d8c0d2000181806303332123f30e800c3048db157ee0000603031b11236141989746cbc0018181b126c50cb36b80182362bd99db2800218408610140da592c06c934983c0000030c1b0a0020520503d8635db5858c300000f6318907456567801fddf600f00300030c6c36d29821040a1b1ad63000d8a6ef8181b546556d8fffa1b15fccdae00630da4c46a6c514500000000001b600000c0120900f0002051418014550000006f000146c0000000001bc00000c00a0a1e0013000003c03020514602c0006102aa80fc0b580007e003b8000fc0240a36058006ca1c037440a30b0032381c0000000030000c300004024000301b001050030f04c000000c00c0010401b1b1b0051450f7bc36c00060600420ccc124fff3f0030c1236c55fb800018020c6c114de586613f9b2f00060106c15bd631edae00608d8af6676c00000000c00030c00000000000c06c0000000c3c13000000300300000006c6c6c0000003def0db000181800003330003ffcfc00c3048db157ee0000600031b000379619807e6cbc0018001b006f58c3b6b80182362bd99db0000000000000000db79bd86db3d9b3fcf00030f00000000000003de7bfdbdbdbff0c300f7bc00075d7d67fbdffffed8fff3f0030c0036c01fb800001bdef6fcc0de07ffedf9b076556defffe9bd7feedae00600d80f6636ff14514500514003b6d86c000000000ff3c000001ecfc55154154ef79efc6c6c6ff00003bdefe000000001fef7333e003ffc0000007b6dbc07e1ebaa9ff7bdbf30ffe9fffb7fff5c00037adbb06f07fbb618003db783c7ed900a00a021280861018683480c321920cc300000004c022088488414a2bfd2d2d2ff0c300000036c2494942a95fbbbed8000000000012000540004110895eb4bcc0005fddec0002821144afdbe8001ee00000000800a000403f14514500514003b6d86c018607024330c088614a4fc55154154ef79efc48484bf00003a94ae001450d08aa57222e000000fc886129692c000febaa9ff7ad2f30ed69f77b01db4111092ad2b0005fb800a11095a5801f6020000000000000000186c36c0c361b60cf3f00000000000000000014b2fff6f6f6ffffff000000002494942ad7fbbbffc000000000000000000000000097fbdbffc0007ddfe0000021144bfdbfc001ef000000000000000003ffc5fc517f14517f7dbedb0000000033cfc00000b7ffddf75f75fffffffdbdbdbffffffeb5afff0000000ab5feeefff00000000002dfb6ff001fbeebfffef6fffed7ff77f81dbe000012ff6ff0007bc00000017edf8077000001401450051450186c36c02090490cf3f045152dc004411411414b2c0000000ffffff00003ffc020a0a2ad60003ffc000ff04514b6003fc07808228960003ffc01f801fe000f8008a4b003fc03e0f007808a5807e0e1c1bffc5fc517f14517f7dbedb030d86d800000228a800ffddf75f75fffff00000000000000000000009252500000000000000000228a0000000001fbeebff8000000000000000000008450000000000000000045000000000000001401450051450186c36c02090490cf3f045152dc004411411414b2fff6f6f6000000fad68000020a0a2ad7fbb8003aaa0004514b7ed8035000822897fbd8003b407dc0007600008a4bfd803681e01b0008a5fb01a1c0c3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000ffffffffff8000000000003ffffff80000001fffffff800000000000000000003fffffc00000000000007fffe000000000fffffffffffffffffffffffffffffffffff00000003ffffffffffffffffffffffffffff00000003ffffffffffffffffc00000000000000000007fffffffffffffc0007fffe00000ffffffffffc001ff000000000000000003ffffffffffffffffffffff00000000000000000000fffffffffffffff0000000000000000000000000000000000000000000000000000000001fffffff800000000000000000000000000000000000000000000000000000000000000ffffff00003ffc0000fff000fffff00fc0303c0ffffc8c7fc30707ff0c30ffdce036c19e7ffe99feddfdb7ecc0a800000000000000007ff87e03fc0ffc1c2febf400001ffe3f3fcff830f78000000000000000028a28a28a3ffffff6db6fff6db6c001554000000000aeafabfffffffff516160014514000000000000000000000000000000000000000000000155fffffab0054000000000000000000000000000000000000000000000000000000000ffffff00003ffc0000fff000ff000ff03c303c0ffffc8c7fc30707ff0c30ff231fc93d9e7ffe99feddfdb7d33f57ffffffffffffff807ff87e03fc0fc3e3afebebffff1ffe3f3fcfc7cef77ffffffffffffffffc000000003fffffc0000fff00003ffc003fc00000000c0f03ffff231ff0c1c1ffc30c3fc0000000679fffa67fb77f6df000003ffc0fc7f8fcf9c01ffe1f80ff03f0000bfaf81e3987ff8fcff3f0003dc7197fffffffffffffa28a28a28ffffffdb6dbffc000000000000fff00fc2babeafffffffffc0000000000000dce036c19e7e0099c0ddc1b6000000fff03f1fe3f000557ffffe0000003c1c2e0b0078e01ffe3f3fcfc000f70001fffffffe01fc0000000000000000000000006db6c00155403ffc03f00c0f03f000231c0000000000000000000000679f8026700000000000003ffc0fc0000000001ffe1f8000000000000000000007ff8fc00000000000007fffe00000000000000000000003f0000001c000000700003000fc03800000fc0fc0071c00007070000c323070918007e7e01ce01dc06d30c5203f00700e030610001f80e001c00c3830ee3693862007e0701c0c70c735c6407e3838632edfc0000a28a28a28fc01b6db792001b62a01500fc007028aaabfabf6ffff860c016218405133804b0451f80267024704980000000fc01c0380ce185557effc0588147030b82c00e19055f8fca72b0003dc00001f8e0e1f33b8030c3000000c30c04900092124db00055500abf00fc0303c0fc0008c700000000000000000000001147e0099c04c0090000000abf03f0b014000007ff87e00000000000000000000157e3f1605000000000157ffac280000000000000000000fc00000070000001c0000c0000c01000003f03f001c700001c1c00030c0063009001f9f8073807701b00cc140fff1f83f0f1e60007e03800700301823b8d8afdec01f81c07030309ccfff81f8e0e18cbb7f00000000000003f0000001c0000007000030000000000000fc0fc0071c00007070000c300000000007e7e01ce01dc06c0000003ffc7e0fc3c798001f80e001c00c0000ee3603f7b007e0701c0c000731ffe07e3838632edfc0000a28a28a28fc01b6db700000000000000fff07e28aaabfabf6ffff00000000000001bf9c6f6dd1f9ffe73ec77d9bfc03c00fff1f83f0f0005557eff80000007e3dbbede0fde3d5ffffa7ebfcf7ff7ff81f8e0e1803b3f000000000000000000000036cdb6d8fd554abffcff8f3fc0fc0fdbc71c51b00001450006f001b03747e7ff9ce0000003f00f0abffffe00003861ffffbfe2d60551f8f0ee3603f78f57fff00003f3c731ff957ff8001ccecf80000000a00028a000060360048240c0a28400c301200aa2a82a80f79e28020e0ca021843d8c0d21d14141e630c441923c00c0000000000001e6145506f10832213615a26960000d954379244a6c573b000000000000c8040c0000c30030c003802412046c934983d5542abac7f8f3fc0f00f1bc61851b00001450006f001b00745050798d80cf024f00302a8a1ed06e15821fffe3fc2d60551f8f08824024506550dea0e85b14420006550f41c2c488040000000a00028a00006036000000000000000c3c1300aa2a82a80f79e000000000000003def0db1d74741fef0ccc1b63ffcfc00000000000000145506f00000003797e67b7e0001954379244a6f5f3b80000000000000000000000000000000000000006db3d9b3fdf52abaf7fff3fcff0ff3bde7bf1b1b1bfc5145ef7bfb6c75d1d07fbc0000000fff3f2a8a1ec00001fbffffe7fdef6fdd7ffff99edfe4d76550de00001bd7cee000550f0000f79b0000000000c00030c00010090000c06c0041400c3c13000000000000000006c6c6c0145143def0db000000000003330493ffcfc0000000db157ee0000000031b045379600007e001c0000001b056f580380180000362bd80c103003000cc0030c1040a0480c321920cd3508a2a2dff330cc0cc3a9453f121212fc5145ea52bb6c000000000033306d8000000000000490a8007e798769eb4bdd7b5f8000000000000000491280000000000000121400000000000000c00030c00010090000c06c0041400c3c1300330cc0cc0528a00484848014514294a0db09a6260aa502220492aa8fc330c290921554e061982502120452517e67b01934086612812054a5f3849406614242a9e624000000000000000000000000c361b60cf3f08a2a2dfff33cc3cc3eb4d3ff6f6f6fffffffad6bffc0000000000000000000000000000000000007e798769fbdbfffb5f80000000000000000000000000000000000000000000000f00f3c03cf3c061b0db038fc7fc33cfc33cfcb7000000000000000ffdbdbdbffffffeb5afff00000000007eeefffeaabfc0000007b6ffd5e00000007ef6fffed7e0000000000000003f6ffdaf80000000001edfeb80000003c03cf00f3cf0186c36c0e3f1ff0cf3f0cf3f2dfff33cc3cc3eb4d0000000000000000000003d96161d528000000000000f30c34800000007e79876800000000000000000000de61b400000000000001e61a0000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000001fffffffffffffffffffffffe0003ffffffffffffffff80000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000007fffffffffffffffff80000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff00003ffc0000fff000ff000ff03c0000003ffc000fc00000ff00003f0007c01c0001fe003e003c01c00f03fff03f1fe3f3e7007ff87e03fc0fc3e381e0e1f8e61ffe3f3fcfc7cef77c64000000000000028a28a28a3ffffff6db6fff92493ffeaabfffffffffa2a0a80fffdce3fa28283fe8a28ff739fdb7679f80267037706d84cc1500000000000000155fffffd4ffabffffeb82c280000000000000000000000000000000000000f3cf3cf3cffffffdb6dbffffffffffffffffffffffc303c0fc0008c70030707000c30c02318092000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc0000fff00003ffc003fc003fc0f0000000fff0003f000003fc0000fc001f00700007f800f800f007003c0c003f038070306201ffe1f80ff03f0f8e0783861c647ff8fcff3f1f3bdd8e6ffffffffffffff000000000ffffff00003ffc0000fff000ff000ff03c0000003ffc000fc00000ff00003f0007c01c0001fe003e003c01c00f0300000000000000007ff87e03fc0fc3e381e0e180001ffe3f3fcfc7cef76001fffffffffffffe8a28a28a3ffffff6db6fff92493ffeaabfffffffffa2a0a80fffdce3fa28283fe8a28ff739fdb700000000000000000000003ffc0fc7f8fcf9d55fffffd4ffabffffe000001e3987ff8fcff3f1f3bdd8007fffffffffffc0f3cf3cf3cffffffdb6dbffffffffffffffffffffffc0000000000000000000000000000000000019e7e0099c0ddc1b6133054fff03f1fe3f3e7007ff87e03fc0fc3e380000000001ffe3f3fcfc7ce000001fffffffffe00000000a28a28a280001b6db0004924800aaa00fff07e0000a80a8000e38000282800028a0039c03698001fd803c807903b00e840fc01c0380c18455500fc14a02a87e3d03c1c2e1885400e0a0281c32110000000000000003fc30c3cf3cf3cf00926db6c36dffff8ffffcabffcff8c3c00000fd3001cc38000730c0034c00d205147e0099c091c126133054abf03f14e2b3e7007e007003e00f03830000000000150038280a070c732001501c5051cced000000a28a28a280001b6db0004924800aaa00fff07e0000a80a8000e38000282800028a0039c036000000000000000000000000fff1f83f0f1e655500fc14a02a87e3c000000fdefd407e3a0e8fcf6337ff80000000000000c30c3cf3cf3cf00926db6c36dffff8ffffcabffcff8000000000000000000000000000000000003747e7ff9cfb1df66ff33f5abfffff4febfff9ffe03f07fe0ff1f8f0ee362bf7bf501f8e83a3f3c001fff501c5051cc00fc000000000000000000000000000000000000000000000003f03f001c700001c1c00030c0063009001f9f8073807701b00cc140fff1f83f0f1e60000000000000000003b8d8afdec00000000000001ccfff80000000003b7f030c30c00c30000124824006db0d803fcf02a8a07b30000f00f02018630003838c0030c80632048745050798c3110648f33352a8a1ec490a9fb986002406300cc120a088242a453000000000000018cc000000000000112000000000fc003f0000070380001c0e000c3000c3012000003c03c0018600001c1c00030c0063009001e1e0063007701b00cc140f3c1b03f0f1e61e7806c07380cc361422090a914d9e0361384c6c5108c959e030706312265030c30c00c30000124824006db0d803fcf02a8a07b000000000000000000000000000000000000075d1d07fbc33306d8fff3f2a8a1ec490a9fbf8600641e303cc321a799edfe4d7000000000000000000000000000000000000000000000000000000000000000000000000000000ff3fc3fc0f79e00fcfcfc03cf3c3def0db1ffe7e1fef0fff1ff3ffcfcff3c7b1ff3f7ee000000000000000001e67b7f935c000000000000073bc95800000000066e5000fc0fc003f000038e07000e381c00cc300cc302900330cc0cc029450036363600f3cf0a52836c59616055283bb87fcaaa3f330c1486d8fd53f8600641e303cc321a0000000000980120b02c242800000180106061080000000000000000000000000000000000000000000000ffccf30f30fad34ffdbdbdbffffffeb5affff65858754a7eeefffeaabffcc30d27b6ffd5e0000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000a28a28a28000000db6d80024924000aaa00fff00fc28a82a00003738028a0a000a28a00dce036c261800166012202482cc0a8fff03f1fe3f3e7550007815002a03c1c50141478e61ffe3f3fcfc7cef7639a00000000000003cf3cf3cf00000036db6000ffffc003ffc03ffc03f0f3f0fc0000dce00f3e3e003cf3c037380db0ffff807ff07ff0ff8ffc3f3ffc0fc7f8fcf9c01ffe1f80ff03f0f8e0783861c64000000000000000000000000000000000a28a28a28000000db6d80024924000aaa00fff00fc28a82a00003738028a0a000a28a00dce036c261800166012202482cc0a8fff03f1fe3f3e7550007815002a03c1c50141478e600000000000000000001ffffffffffffffcf3cf3cf00000036db6000ffffc003ffc03ffc03f0f3f0fc0000dce00f3e3e003cf3c037380db0ffff807ff07ff0ff8ffc3f3ffc0fc7f8fcf9c00000000000000000000000000007ff8fcff3f1f3bdd8e6ffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff87e03fc0fc3e381e0e187191ffe3f3fcfc7cef7639bffffffffffffff0c30000000000024800000db000003f0002a000380c30000000090000c30000030c00024000900dd00007e006c00d80fc03c2a000e0500a0e187e000e01f003c07030781c18e1885400e0a0281c32110e6d40714147344bf00003ffff000000007fc00001ff00003f0003f001c00003ffc00003f00000ff00000fc000f800e001fe0007c003c00e00f00c03f00700e03061007e007003e00f038301e0e187191f80383e0f070cf7639bf81c7c79cdffff0c30000000000024800000db000003f0002a000380c30000000090000c30000030c00024000900dd00007e006c00d80fc03c2a000e0500a0e180000000000000000000000000003d407e3a0e8fcf6337ffd40714147344bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe03f07fe0ff1f8f1fe7e7bf7bff81f8fe3f3f3dfffffff81c7c79cdfffc0fff000000000007e000001f800000f0000f00018003ff0000001f00003fc00000fc0007c001c01f80001e000f001c03c00c0f000601c030608618009018c03304828661b1e914e600482c0b090a73bc95e00418184266e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078600641e303cc321a799edfe4d7980120b02c2429cef25780106061099b968a28a28a0000000000000092490000000000000000a2a0a8000000000a2828000000000000000098600000004880000000000000000000000015400000540000000014000000003800003000000040000000000000000000492480000a28a0000000001240092000000000000012428002a000000124400a0000000000000011401800000902000000000000000000000002054000082800000002100000000150000280000008000000000000000000000000000000000248000000000000000002a00000000000000009000000000000000002400000000000000000000000000002a00000500000000000100000000080000000010000000000000000000000054001400004000140012480492028000000008090484000000000000050010a10a00000050044440000000000000080505000004110000000000000000000000008214000211000000008800000000850001100000040000000000000000000000000000000001812090000000000000010a28000000000000060820000000000000018210000000000000000000000000010a2800224000000000090000000048000000009000000000000000000000021400880002000000000000000000000000000000000c00000000080000000000000000000000000000000000000000000180000000003000000000200000020000000000000000000000000000000001200000240000120000100001000080014014048501248000000004108848000000000000004411211200000004848480000000000000020909000002220000000000000000000000008224000212000000011000000000890001200000080000000000000000000000000000000000c3118900000000000001124a00000000000002945000000000000000a52800000000000000000000000001124800248000000000128000000094000000012000000000000000000000022400900004000000000000000000000000000000000cc3000000148000000000000000000000000000000000000000000154a00000002aa80000005200000540000000000000000000000000000000025000004a0000240000280002800100001401450051450000000002090490000000000000004411411400000009090900000000000000020a0a0000044400000000000000000000000082280004240000000220000000008a000240000010000000000000000000000000000000000061b0db000000000000011454000000000000052cb0000000000000014a5000000000000000000000000001145000490000000000258000000128000000024000000000000000000000022801200008000000000000000000000000000000000cf3f000002dc0000000000000000000000000000000000000000002ad600000005550000000b600000a8000000000000000000000000000000004b000009400004800005800050002000000000000000000000000000000000000000000000000000000000000000003fffffc0000fff00000000000000fff0003fc000000000ff01e00000000000fff007e007ffe03fc00000000ff00f83f81f8000001f8387c7000000000000000db6d80000000000aaa00000000000000000003738000000000a28a0000000000000001660000024800000000000000000000000007800002a0000000140000000001c000300000080000000000000000014514514500000000000000000000000000000000005150540000000000000000000000000000000000000000000000000000000000000000000aa00000000000000000000000000000000000000000000000000000000000000000000000000248036c00000000540a80000000000000000008c0e00000000492028000000000000009830000121000000000000000000000000007000010a00000008800000000038000a000004000000000000000002186100001451400000000000000000000000000380860500054000000000000000000000000900000000000000000000000000000e0000a000100a800000000000040000000020000000000000000000000007001400040000000000000000000000000920000000000540000000000000000000000000000000000000000008a000000000000000000005400000000000000000000000000000000000000000a800000000000000000a80000000000000000000000000000048246000000000514800000000000000000001860000000050124800000000000000063000021200000000000000000000000000300001120000000900000000001800120000080000000000000000028002184086101400000000000000000000000001b0a002052050000000000000000000000018900000000000000000000000000006c00128001040a000000000000a000000005000000000000000000000000300240008000000000000000000000000c0120900000020514000000000000000000000000000000000000000c00a0a0000000000000030205140000000010000000000000000000000000000240a000000000a00001440a00000020004000000000000000000040240000000001050000000000000000000010400000000051450000000000000000420000124000000000000000000000000002000011400000012000000000010001400001000000000000000000028028084a021840000000000000000000000000130088221221000000000000000000000000db000000000000000000000000000048001500010442000000000001600000000a0000000000000000000000002002800100000000000000000000000006181c090000022185000000000000000000000000000000000000000514342000000000000003f22184000000003800000000000000000000000000044420000000016000028442000000600080000000000000000000000000000000000000000000000000000000000024242400000014a500000000000000111000155400000000049002a000000000109000128008807e241c0000000900250043921800001201408c900028028a00a28a0000000000000000000000000000008822822800000000000000000000000000000000000000000000000000000000000000010450000000000000000000000000000000000000000000000000000000000000000000000000000000030d86d800000228a80000000000000000000000000000000000000009252500000000000000000228a000000000000000000000000000000000000008450000000000000000045000000000000000000000000000000000000000000000000000000000000000000003ff6f6f6000000fad680000000000001fbb8003aaa000000001ed8035000000001fbd8003b407dc0007600000000fd803681e01b0000007b01a1c0c000000000000000000000000000000000003ffc03f0000000000000000000000000000037380db000000000000000000b302a00000000000000000000000000000f07000005000000000000000e0c0020000000000000000000000000000000000000001b6db000555000000000000000000000000145858005145000000000000000000000000000000000000000000000000000000ac015000000000000000000000000000000000000000000000000030c30c30c0000009249000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0380000000000000000000000000000230709180000000000000000130c520000000000000000000000000000038300000900000000000000070c00400000000000000000000000000000000000000092001b62a01500000000000000000000000860c016218405000000000000000000000000000000000000000000e18000000040588140000000000001000000000000000000000000000073008030c3000000c30c0490009200000000000000000000000000000000000000000000000000000000000000000004c00900000000000000b01400000000000000000000000000000000000001605000000000000002c28000000000000000000000000000000000000000000000c010000000000000000000000000000000630090000000000000000000cc140000000000000000000000000000018200000a0000000000000003080080000000000000000000000000000000000000000120903028a100000000000000000000000a0083832808610000000000000000000000000000000000000000007980000000420c88400000000000030000000000000000000000000000320103000030c00c3000e00904810000000000000000000000000000000000000000000000000000000000000000006033c0900000000000041b85000000000000000000000000000000000000283a1000000001800010708000010000000000000000000000000000000000000000000000000c00c0010400000000000000000000000060600420000000000000030c1200000000000180200000000000661201b2800060100000000310da80060800000646800000000000000000000000001009000828000000000000000000000000909090028a28000000000000000000000000000000000000000000000000000042408a0000000000000000000000000000000000000000000000003003000cc0030c1040a04800000000000000000000000000000000000000000000000000000000000000000033306d8000000000000490a8000000000000000000000000000000000000491280000000000000121400000000000000000000000000000000000000000000000000330cc0cc0528a00000000000000000000009a6260aa50000000000000330c2900000000061982500000000001e67b019340866128000000073849406614000006624000c00c30030c30020904900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffccf30f30fad34000000000000000000000f65858754a0000000000003cc30d200000001f9e61da0000000000000000000037986d000000000000007986800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff03f1fe3f3e700000000000000000000000078e600000000000000001c6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000679f80267037706d84cc15000000000000000000000000000000000b82c2800000000000000000000000000000000000000000000000000000000000000000000000000000000303c0fc0008c70030707000c30c0231809200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f03807030620000000000000000000000001c6400000000000000000e680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260007f600f201e40ec03a10000000000000000000000000000000040f070800000000000000000000000000000000000fc00000000000000000000000000000000000000000030f000003f4c00730e0001cc3000d30034810000000000000000000000000000000000000000000000000000000000000000000000000000001cc80000000000003b4000000000000003f0000001c000000700003000030040000000000000000000000000000000000000000000000000000000000000000000000000001f80e001c00c0608000000000007e0701c0c0c200000007e38386320000000000000000000000000000000000000000000000000000000000000000000000000000000000006060018c008802403302800000000000000000000000000000000441214000000000000000000000000000000000000000000000000000000000000000000000000000000030000f00f02018630003838c0030c806320480000000000000000000000000000000000000000000000000000000000000000000000000000018cc000000000000112000000000fc003f0000070380001c0e000c3000c301200000000000000000000000000000000000000000000000000000000000000000000000001e7806c07380cc361400000000019e0361384c6c50000001e03070631000000000000000000000000000000000000000000000000c03003000420800c0c0c0030c301084049000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f03f000fc0000e381c0038e0700330c0330c0a40000000000000000000000000000000000000000000000000000000000000000000000001e18019078c0f30c8680000000002600482c0b090a00000060041818420000fff03f000fc0000fc703803f1c0e00f30c0f30c0d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe3f3fcfc7cef7639a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe1f80ff03f0f8e0783861c64000000000000000000000000000000000000000000ffffff00003ffc0000fff000ff000ff03c0000003ffc000fc00000ff00003f0007c01c0001fe003e003c01c00f03000fc0e01c0c18800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380070300c0e0c4227190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8003807c00f01c0c1e0706386200000000000000000000000000000000000000ffffc00000001ff000007fc0000fc000fc00700000fff00000fc00003fc00003f0003e0038007f8001f000f003803c0300fc01c0380c18400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600004018003002010601818408400000000000000000000000000000000000fff000000000007e000001f800000f0000f00018003ff0000001f00003fc00000fc0007c001c01f80001e000f001c03c00c0f000601c0306080000000000000000000000000000000000000000000000000000000000000fc0000000000000e00000038000000c0000c0000803f00000000380003f000000fc0000e00038038000018001c003803000c0c00020180302040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2c160b021000000000000000056ab55aae7110000000000000a8542a154e154b807a000000142a150a91bea36f289ba000000000001cb713adb4e3686c004ba5d2e986c8d000000000000924924928d849b5c620000001168b45a39ac8d6aa31a80000000000016b4d0ed2433445400000000000000a5a08267a05427b3d9ecface3e334480000000e8743a1dd9876659d5940000000000010324e0c837b1c3a00000000000000718c6b629a916000000000000000032c433b0cc0603018d846260984c8000000000000a300b8bf2daf82200000000000000417a575e158e800000000000000001abb29ae8000000000000000000000b5c8000000052e09ab7262d80e00000000000000196a485a11cc0000000000000000006b3222c80000000000000000000001588000000000000000000000051288000000002c084000000160af0000000ad57100000056ab15600002a154a91e80150a75329400a15228d440050a813e9e00000729d4e0d800004ca6d34514c80000004ba6068000025d2c95000012494498c4009248a411e0045a391a8c0022d148944000002d43a1854000021508830000052824080000003f200a27f3f000007b3e9f048003d9e8f278001d0ee763a800e873391c40000101c0de1d00000dc6d36000001c359a80000001a4d00000000326700000000032144cc6532000c0633118400602f978ba0000050b85b08800005a2c96000000815cac0000000aa5400000000d298000000001480000000001600000000000289409e4e00000144d2601c0000259289200000189047000000046228000000019100000000008600000000001000000000000000000000000000000000000210000000001048000000007e3e1e800003c1d8e800001c8e06e36000d46800000006632188000030178b80000168b0562a000005228138004c251200000231108400001007c3c1d00000381b0d00000000c86000170b05400000a04c241100000200f070000000068300000000001600050241007000000c05020000000018080000000000200000000000,bitsTable⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem rows0 : tab0.checkRows = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem masks0 : tab0.checkMasks = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem sound0 : tab0.Sound := ⟨rows0,masks0⟩
def i0_0 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179]
def t0_0 : List (List Nat) := []
def q0_0 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok0_0 : Verified tab0 i0_0 t0_0 q0_0 := ⟨by decide +kernel,by decide +kernel⟩
def i0_1 : List Nat := [705,704,703,702,701,700,699,698,697,696,695,694,693,692,691,690,689,688,687,686,685,684,683,682,681,680,679,678,677,676,675,674,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,657,656,655,654,653,652,651,650,649,648,647,646,645,644,643,642,641,640,639,638,637,636,635,634,633,632,631,630,629,628,627,626,625,624,623,622,621,620,619,618,617,616,615,614,613,612,611,610,609,608,607,606,605,604,603,602,601,600,599,598,597,596,595,594,593,592,591,590,589,588,587,586,585,584,583,582,581,580,579,578,577,576,575,574,573,572,571,570,569,568,567,566,565,564,563,562,561,560,559,558,557,556,555,554,553,552,551,550,549,548,547,546,545,544,543,542,541,540,539,538,537,536,535,534,533,532,531,530,529,528,527,526]
def t0_1 : List (List Nat) := [[638,386,236],[638,608,236],[638,608,523],[632,380,235],[632,602,235],[632,602,513],[629,599,233],[629,599,512],[623,593,501],[620,590,500],[608,491,236],[602,486,235],[581,223,130],[581,386,223],[581,386,236],[581,491,130],[581,491,236],[581,491,386],[577,486,380],[571,480,372],[554,218,165],[554,218,204],[554,341,204],[554,341,218],[554,483,455],[548,477,447],[543,186,107],[543,346,186],[543,417,107],[543,417,346],[541,342,206],[541,412,206],[541,412,342],[540,113,76],[540,113,104],[540,341,204],[540,357,204],[540,357,341],[538,407,338],[537,352,337]]
def q0_1 : List (List Nat) := [[581,491,386,236],[554,341,218,204],[541,412,342,206],[540,357,341,204]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok0_1 : Verified tab0 i0_1 t0_1 q0_1 := ⟨by decide +kernel,by decide +kernel⟩
def i0_2 : List Nat := [525,524,523,522,521,520,519,518,517,516,515,514,513,512,511,510,509,508,507,506,505,504,503,502,501,500,499,498,497,496,495,494,493,492,491,490,489,488,487,486,485,484,483,482,481,480,479,478,477,476,475,474,473,472,471,470,469,468,467,466,465,464,463,462,461,460,459,458,457,456,455,454,453,452,451,450,449,448,447,446,445,444,443,442,441,440,439,438,437,436,435,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,401,400,399,398,397,396,395,394,393,392,391,390,389,388,387,386,385,384,383,382,381,380,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,346]
def t0_2 : List (List Nat) := [[491,386,236],[486,380,235],[417,346,207],[412,342,206],[399,331,193],[396,328,192],[364,223,130],[357,341,204]]
def q0_2 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok0_2 : Verified tab0 i0_2 t0_2 q0_2 := ⟨by decide +kernel,by decide +kernel⟩
def i0_3 : List Nat := [345,344,343,342,341,340,339,338,337,336,335,334,333,332,331,330,329,328,327,326,325,324,323,322,321,320,319,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,285,284,283,282,281,280,279,278,277,276,275,274,273,272,271,270,269,268,267,266,265,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250,249,248,247,246,245,244,243,242,241,240,239,238,237,236,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,211,210,209,208,207,206,205,204,203,202,201,200,199,198,197,196,195,194,193,192,191,190,189,188,187,186,185,184,183,182,181,180]
def t0_3 : List (List Nat) := [[341,218,204],[321,186,107],[307,177,97],[292,218,165],[292,218,204],[281,147,77],[279,113,76],[279,113,104],[279,182,165],[279,268,76],[279,268,113],[279,268,165],[279,268,182],[268,113,76],[268,182,165],[258,174,156],[254,147,77],[252,87,76],[247,140,72],[246,80,71]]
def q0_3 : List (List Nat) := [[279,268,113,76],[279,268,182,165]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok0_3 : Verified tab0 i0_3 t0_3 q0_3 := ⟨by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def indices0 := ((i0_0 ++ i0_1) ++ (i0_2 ++ i0_3))
def cs0_3 := ((t0_0 ++ t0_1) ++ (t0_2 ++ t0_3))
def cs0_4 := ((q0_0 ++ q0_1) ++ (q0_2 ++ q0_3))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem good0 : Verified tab0 indices0 cs0_3 cs0_4 := (Verified.pair (Verified.pair ok0_0 ok0_1) (Verified.pair ok0_2 ok0_3))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ix0 : firstList tab0.n = indices0 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all0_3 : tab0.allCliques 3 = cs0_3 := good0.three ix0
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all0_4 : tab0.allCliques 4 = cs0_4 := good0.four all0_3
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
def perm0 : List Nat := [83,531,4115,139,1035,8203,643,4227,1091,8259,5123,8707,90,538,4122,202,1546,12298,706,4290,1602,12354,5634,12802,153,1049,8217,209,1553,12305,1217,8385,1665,12417,9729,13313,664,4248,1112,8280,5144,8728,720,4304,1616,12368,5648,12816,1224,8392,1672,12424,9736,13320,5312,8896,5760,12928,9792,13376]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem enumeration0 : (List.range tab0.n).map tab0.get = enumerate perm5 perm0 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def tbl0 : Lists := ⟨cs0_3,cs0_4⟩
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
def tab1 : GraphTable := ⟨724,0x68911941a24385068911161a24285868910a61a2418986890d181a2426606890ca81a2416a068908b81a2414e068911845a24381168911065a24281968910265a2408996890d085a2426216890c285a2406a168908385a2404e168911829a24380a68910869a24181a68910169a24085a6890c889a2416226890c189a24066268904389a2402e26891102da24280b6891084da2418136891014da2408536890888da2414236890818da2404636890428da2402a36890d031a24260c6890c851a2416146890c151a24065468908871a24141c68908171a24045c68904271a24029c4c90e14132428584c90626132426604c905a8132414e04c90e04532428194c90226532426214c901a8532404e14c90e029324181a4c90216932416224c90198932402e24c90a02d32418134c90214d32414234c90118d32402a34c90983132416144c901951324141c4c901171324029c65110b41944331065110a6194423186510546194432a065108b8194414e06511034594431116511026594421196510146594430a16510838594404e165110329944310a65110169944111a65100c6994430626510438994402e26511022d944210b6511014d944111365100c4d94420636510428d94402a36510c23194420cc6510c15194410d465100b51944205c65104271944029c2d106340b4417102d106260b4415182d105a80b4414e02d102344b4407112d102264b4405192d101a84b4404e12d102328b44070a2d102168b44031a2d101988b4402e22d10222cb44050b2d10214cb4403132d10118cb4402a32d101a30b4404cc2d101950b4402d42d101170b44029c4590cc4116423184590546116422e04590538116431114590846516405194590838516404e14590c429164111a45900c6916410e245900b89164210b4590444d16403134590428d16402a34590833116410d445900b51164109c45900a70a64171029905460a6414e029901c44a64051929901384a64070a29900c68a6402e22990142ca64031329900a8ca6404cc29900b50a64029c64a10a6192832a064a08b8192814e064a1026592830a164a0838592804e164a10169928306264a0438992802e264a1014d928206364a0428d92802a364a0c151928205c64a04271928029c2ca06260b2816a02ca05380b2808992ca01a84b2804e12ca02168b2806622ca00b88b2808532ca0118cb2802a32ca01950b28045c2ca00a70968151825a05380968051925a01384968031a25a00b88968031325a00a8c96802d425a00a7112c32a044b08b8112c14e044b0c28512c20e144b0138512c306244b0438912c02e244b0818d12c10a344b00a8d12c205c44b0427112c029c28b05a80a2c14e028b01a84a2c04e128b01988a2c02e228b0118ca2c02a328b01170a2c029c2530538094c04e125300b8894c02a325300a71a20c6426882e109a20c60a6882e029a20c4436882a10da20c2836882620da20c40b6882a02da20c08b6882222da20c2136882604da20c0536882214da20b44468829911a20b28468825a11a20a2c468825311a20b40c68829831a20b08c68821a31a20a0cc68821331a20b21468825851a20b05468821951a2090d468820b51a20a21c68825071a20a05c68821171a20909c68820a71320b8424c82e029320a8434c82620d320a80b4c82222d32098134c82214d320a6444c825a1132094c44c829831320868c4c82133132096144c82195132082d44c825071320845c4c820a71940c2c26502cc09940c0ca6502c429940c28365028c0d94095036503022d940a10b6502142d940c0536502444d94083136502ca11940a2c465025311940b08c6502833194084cc6502c15194090d465020b51940a05c65024271940829c2d026308b4097022d022328b40870a2d02620cb4095032d02222cb40850b2d02214cb4083132d025a10b4094c42d021a30b4084cc2d021950b4082d42d021170b40829c4582cc09160b10a45828c0d16095034582842d160850b4582444d160831345828b1116094c44582833116084cc4582435116082d445824271160829c29825c08a60870a2982540ca60850b29820c4ca6094c429821330a6082d429820a71a04c60a6812e029a04c40b6812a02da04c2136812604da04c0536812214da04b40c68129831a04b21468125851a04b05468121951a04a21c68125071a04a05c68121171a04909c68120a71304b80a4c12a02d30498134c12214d304a60c4c12585130486544c125071304845c4c120a71844c0ca6112c429844c08b6112842d844c0536112444d84483136112c231844a0cc6112c15184490d461120b51844a05c61124271844829c0d122328344870a0d12222c344850b0d12214c34483130d121a3034484cc0d12195034482d40d121170344829c4192c429064a10b4192444d06483134192833106490d441920b51064909c41920a70264870a0992142c26483130992133026482d409920a71908c21a64230169908b2226422c189908c2136423014d908a2236422508d908a0636422118d90890a364220a8d908b2146422c151908a21c64225071908a05c64221171908909c64220a70b08981a2c222168b0896222c221988b0898132c22214cb0894232c22118cb0882a32c225850b0886542c225070b08845c2c220a71828c05a60a2c189828c05360a2818d82890a360a20a8d828b05460a28171828909c60a20a70328885a0ca2198832888530ca2118c32882a30ca21950328845c0ca20a70868911a21a20c6886890e221a20b88868911321a20c4c86890a321a20a8c86890d421a20b50868909c21a20a70168831a05a20b88168831305a20a8c16882d405a20a7110cb2224432c18910ca2234432508d10ca0634432118d10c90a344320a8d10ca21c4432507110ca05c4432117110c909c44320a70a0c962228321988a0c94232832118ca0c82a328325070a0c845c28320a7102cb06240b2818d02c90a340b20a8d02ca05c40b2427102c829c08b2198822c846308b20a8c22c845c08b20a7084c90e221320b8884c90a321320a8c84c909c21320a7014c82e205320a8c14c829c64850a0d921408b6485014d921328464848b1192114c46484c23192120cc6484133192130546484435192102d464848171921109c64840a70b2118832c84222cb2108532c845a10b2114c42c841a30b2104cc2c841950b2102d42c841170b21029c2584540c961050b25840c4c96114c42584133096102d425840a7190542136415014d90532146414c151905221c64145071905205c64141171905109c64140a70b0518132c14214cb0516142c141950b05141c2c141170b05029c6095014d825305460948171825109c60940a7032508530c941950325045c0c940a70865111321940c4c86510d421940b50865109c21940a70165031305940b50165029c2434508c90d046324340a8c90d141c2434117090d029c20b4428c82d02a320b4427082d029c04b40a8c12d029c4486ca11121a2c444865311121b08c4486833112184cc4486c15112190d444860b51121a05c44864271121829c28865a10a2194c428861a30a2184cc28861950a2182d428861170a21829c2506531094184cc25060b50941829c4416c851105b05444168871105941c44168171105845c44164271105829c28165850a05865428165070a05845c28160a71025b05440968171025909c40960a70225865408961170225829c2116435084582d421164270845829c05160b50145829c24265070909845c24260a70829909c20a60a70129829c,0xa80a80a80a800006186380282828280028a28a006319c06db08888092415436f8ff3d55540000007e001524000aa800fc03e154000e05400a807071980019805014198141f81f0e39e6e001c038601821184e326dffff3ffbffffea8ea8ea8a80a8028a798639393928283aebaa28295ec67ff6ccc88db49fd12dbfffff5554514002e961f24920faaa05d73fdd55006c74a0ea8367df8181f8c711c9f99d0baffe6fffff241ea3f781e319e6fff25bfff17f9ffffc00c00c000000008208000303030000030c300008420004900ccc00db01f84900a839e00000000180001e00000f000300030180001006000c008041e0001e0060181e01860018102184f241ea3f781e319e6fff920a8ec0c44cbffbafbaea8ea8ea800b28a2bdbdb9393900ffaeba014a528fffeeccc1f6c7f82493fdffdd5d754500a1a5fb4da4338e814556ff5d50257ce4fba12fffd1d0aa5799ecaabf828ab627eaffb48ce9bfd0ab9caf6d70493f70558f5dbf30f30c00c00c00d3482083dbdb0303000ff0c30d6a1080f24eeccc1f6c7fed243a9ff981860001d1201fb0d80330c3a28149e18019078c0f30c869fd1d0aa5799ecaabff450a5934affb48ce9bfd0ab9caf6d7da43a7e85665dbffffbafbafbafba00000003ffdbdbdbd800000000000000000feeee00000000000001ffddff5d7400001ff6fb600000000001fdf74007ef60000001ff5f40007dc00000000000000000ff6c00007f403c00000000000000000000ffff30f30f30f30ff4d34d3ffdbdbdbd80000000feb5ad0000feeee0000007db60001ff99fe1861f5e49ff6fb600003eba801f9e61da7ef6000ed01ff5f40007dc0000007d7401d8000ff6c00007f403c000000fb6000fa070000fff000000000000fc000003fc00000003f000000f800007000f0000e001807000c0219e01f8000161c019c0e00cc302c30291f9e61da7ef6000ed015616154a7dc015540586149d81509c01302456153c150928e00c08b0a70a24abfabfabfabffff00000003fffffffffc00000000000000000fffff000000000000015555fffffe00001ffffff0000000000155ffe007fff0000001ffffe0007fe00000000000000000fffe00007fe03e000000000000000000002ab2ab2ababfabf61863803fffffffffe8a28a006319c024b0fffff92415436f8573c15555d75fe7e001ffffffaa800fc00e05557ee07fffa807031fffff9807ff4198141f8070e19e6ffffc0387ff83f184e326df57f3f3bbfff540540540540000e38e380161616160000000000e739c00000777700000007ff80000aaaa000001fe000adb00000003fc0000aa001e02b00000f00067e000002e00000007f8001e00001ffe00001fe01e000000fff000ff07800008a08a2ab2ab2ab28a79863dbdbffffffaebaa28001ec600d2eefffdb481d00db054e04545155d62e961fb7dbffaaa00c3024145566c7fffea83615fd7d7f8c7ffc9f99d0186126cbfffb7fea097d7e3f9e627f01b05303099fcfd54d54d54540540fbefb8e34b4b6d61630c30000d6bfce4900eef77db00186dffa809eaaaa28a01ffb61e93498f0003aeb301aaa81fc6b58c00fe41e5657e006ef81e01875d781fe184fb7fea097d7e3f9e627fdbfa82ebc7cc8f00008a08a08a08a00b28a2803dbdbdbd80ffaeba00000000000eeee1f6c000000000000440145140a1a46361b6338e800000004114257ef6fba0000a9494aa57ddec000000000000000636cce80294abdc0000000000000000000f75f75d54d54d54ffffbef803db4b4b480ff0c3006b5ad0f240eeee1f6c000db63a81fbabaeaa29fffec632192330c128a949ebaa9ff7ad2f30ed68a9494aa57ddec00002514a5db400636cce80294abdc000001b63a04a5760000450450000000002cb000002424000003ffc00002940007e0011000fc01e01200f030022028a00028d80048240ff3c05143d80a2a86f0212000250002829fef0440155400a29ec481500481bc36029f84150da8240f0c14f10a34ffff75f75f75f75fffffffc0000000000000000000000000000000000000000000001ffbbfebaebffffe00000000000000001fbeebff8000000000000000000000000000000000000000000000000000000000000000000000000fff045045045045fcb2cb2ffc24242427ffffffff94a52fffff1111fffffff249ffff9e23f8a28b6bdb79c9e49ffffed757fffbeebff8000000000156b6bfff8000000005aebfe000009c93ffffd6bfc0000fc0e49fffb5f80038abfabfabfabfffffffffffe9e9e9e9ffebaebaff0000000000ffffffffe00000000015555fffffffffff524fffaabfc00000155fffffd4ffabf0001ffffffffffffe000000000000000ffffffc07fffffe00000000000000000002a82a82a8abfabf79e7bffc9090929e9ca28aaeb6319c024b0cccffdb7f5400380304155545147e7fb6e1249270aaacfc00e05557eff94a72ab7031fffffffffffff98141f8070e1862f24feaf87ffffff84e320070313f3bb37fffcffcffcfffffffbefbffd61616160014514500e739c06db0444704930004938ab01ffffe79e7fffb6eadb00055403fc03e1fffffffab00540f07067e006702e0b000007f81f1e3800124e2ac01fe7dee00000927ab0fffff0000000002a82a82a800079e780000909090000a28a001ec600d200ccc036c1d0000000000140014500606c004024008280c3024145506f042408a3615fd1d1fef799edf99d00000000000204842897d1fb9de600000000000000000f30f30ffcffcffcd34fbefb4b4b6d61635d75514d6bfce7ff600c4403241801240a89f99f861e79d726de93498f5553aeb3fdffff9ff6b58d54fe7de5051e63689a5e0187451ed93584204842897d1fb9de60000240a2e8f66c80003003003000000041040006c6c6c000051450007bde0036c0333002481f836c054380000186180004900db6d805550fff0fc000780300000000000078780630000000001e786c000000db0153f078180000d806d854e3c300030000f30f30f30f30034d34d003db4b4b480ff5d7506b5ad0fff0000000000000000000619806186094248632192334d528a96ff9e61da7ad2f75ed7e000000000000000000000000000000000000000000000000000000000000000cf0cf0030030032cb04107fffc6c6c6fffc5145ffdef7fedbff333fc93fffedbf57e066079e18628d93ffbfdbff7d7fffffe186604a021204525175616154a04413555fd8614848b57dfb7bd7fd6150435792bfdbf5fb0a11ae5fff0cf0cf0cf0cffcb2cb2fffffffffffffffffffffffffffffffffffffffffffffff9e67f9e79f6bdb7ffffffffffffffffe0000000000000000000000000000000000000000000000ffffffff800000000000ffffff000000000000cf0cf0cf0cf00b2cb2c03fffffffc0ffffff07ffff8fff0ffff1ffe7f8fff3fde006601e79e0a1b663f1ff33cfd3cfd6e0619e25ffffffffffea9e9eab5fffffffffa79eb7fffff63fecfdba9eafffff6ff1ff3f74f5fffdfa80a80a80a80fffe38e38fe82828283fe8a28a3fe739cfedb78888f924f55800000015555fffffffffff524fffaabffffffff55fffffd4ffabfffff981ff98fd1f4f99f580000000000fffffffffffffffff00000000000000000fc0fc0fc0fc0fffe38e38ffe3e3e3e3ffcf3cf3fe739cfedb70000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000a80a80000038e000000282800000a280001ce0036000880048050038030415554514007fb601249200aaa0fff0fc55500fc14a02a87e3c1818018c1104819851f8070e1862f241ea3f781e319e6e3200000000000000c00c00c00fc0fc0820838e3030303e3e30c30f3c8421ce4936444704930aa4938ab3dffffe79e01ffb61fffff8ffff3fff3fdfff81fc7ff8ffcfe7c67e006702e0b0660a7f81f1e39e612402a07180610862000920a8ec0c44c8003f03f03f03f0001c71c7001c1c1c1c0030c30c018c6301248777706db0aa7ff8ff3c0001ffff8001ff0000ff8003f003f01c00000000000000000000000000000000000000000000001ff03f07000000000000ff8fce00000000000000c00c00c000008208000030303000030c30002108012400c4403241a81240a8ff981860001d1201fb0d80ff3c3a283d9e18019078c0f30c869e5051e63689a5e67af451ed935ff00000000000000000000000000000000003ff3ff3ff03f03f7df7c71cfcfcfc1c1cf3cf0c37bde31b6c9fff77ffb7fafffffffe1fe1ffe00079f801f8fc00f3c0f3c0d8000780300070030182078780630ee3606629e786cfde7bdf81bc3607818e619dbffc0f0c3c33b377ffffff3ff3ff3fffff7df7ffffcfcfcffffcf3cfffdef7fedbfffffffffffffffffff9e01f8000161c019c0e00cc302c30290186604a06360cf25175616154a7ddff555fd86149dbf579c01302456153df5792be00c08b0a77ae50000003ff3ff3ff0007df7c0000fcfcfc000f3cf001ef780db00fff03fe1f81ff0fce001e001ffe0607e00703f00c3c0c3c261e7fe6f873f0cf3797ffffffffffffffffffffffffffff207e43c9ffffffffffff03f0f3ffffffff000ffffffffffff03fffffc03fffffffc0ffffff07ffff8fff0ffff1ffe7f8fff3fde61fe07fffe9e3fe63f1ff33cfd3cfd6fffffffffffffffffffffffffffffffffffffffffffffff63fecfdbffffffffffff1ff3f7ffffffffa80a80a80a80000e38e380282828280028a28a00e739c06db0888809241547ff8ff3d5554000001fe001524000aa803fc03e154001e05400a80f071980019805014198147f81f1e39e6e001c038601821184e3200000000000000fc0fc0fc0fc0000e38e3803e3e3e3e003cf3cf00e739c06db0ffff0fff1fe7ff8ff3dfffe000001fe001fff000ffc03fc03e1fe001e07f00fc0f071ffe01ff07e1f1fe1e7f81f1e39e60000000000000000000000000000000000ffffffffffff000ffffff03fffffffc03fffffc0fffff07ff8ffff0fff1fe7ff8ff3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00c00c000000008208000303030000030c300008420004900ccc00db01f84900a839e00000000180001e00000f000300030180001006000c008041e0001e0060181e0186001810218412402a071806108621cd920a8ec0c44cbffffffffff000000ffffc003fffffc0003ffff000fffe007fc0fff00ff81f87fc0fc380001ffff8001ff0000ff8003f003f01c01ffe1f80ff03f0f8e001fe00f81e0e01e1807e0e1c6191ff03f071fe7dee7b1cdff8fceffffffffffffff000000000fff00003fffc000003ffc0000ffc0007e00ff000fc01e07e00f0301fe1ffe00079f801f8fc00f3c0f3c0d87fff8ff1fff3ff7fbe1f9f81ef1fe7e1fe79e786cfde7bdf81bc367f9fbffffdbffc0f0cfcf7fff7000000000ffffff00003ffc000003fffc0000fff0001ff803f000ff007e07803f03c61ffffffffe7fffe1fffff0fffcfffcfe7fffeff9fff3ff7fbe1fffe1ff9fe7e1fe79ffe7efde7bfffffffffffffffffffffffffffffffffffff000000000000fc000003fc00000003f000000f800007000f0000e001807000c0219e01f8000161c019c0e00cc302c30291f9e61da7ef6fffed7f5616154a7ddff555fd86149dbf579c01302456153df5792be00c08b0a77ae5000000fffffffff000ffffc0003fffffc003ffff003fff81ff00fff03fe1f81ff0fcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffff03fffffc03fffffffc0ffffff07ffff8fff0ffff1ffe7f8fff3fdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff57f57f57f57fffffffffffd7d7d7d7ffffffffffffffffffff7777ffffffffffffffeaaabffffffffffeadbfffffffffffffeabfffffabffffffffe67ffffffafffffffffffffffffff1fffffff9fffdfffffffffffffffffffff000000000000000e38e380000000000028a28a00e739c06db0000009241547ff8ff3c0000000001fe000000000aa803fc03e000001e00000a80f070000019800014198147f81f1e39e60001c038001801184e32ffffffffffffff428428428000a806186380111111002828a28a006319c06db04440892415436f8ff3ca0014514007e000a00920aa800fc03e081500e020a0a807070601819802114198141f81f0e39e61241c038181811184e326dffff3ffbffff15715715757f57f7df7fffc6c6c6d7d7ffffffff7bdfffffff33377ffffffb6fffffe0aaabaebfe7fffe0db6dfffffcfffffe2aafeff8b5ffff7ffe07e7ffff8efffffff9ffffefffff0dbfffff87ffcfffffff6dffff3ffbffff00000000000000079e7b8e00000000003aebaa287bdfce7ff600000db49fd36fffffe00000000007fb60000000faaa0fff3fc00000fc0000ea87e7c00001f8c001c9f99d1ffffefffff0001ea3f001e019e6fff6dffff3ffbffffc00c00c000000000000000303030000030c300000000004900ccc00db01f80000a839e00000000000001e00000f000000030180000006000c000041e0001e0060181e01800018002184f241ea3f781e319e6fff000a8e00c04cbf11211200042842828a798604848011113aebaa28295ec67ff622044db49fd12dbfffe08809240502e960090484faaa05d73fc208506c0844ea8367c05051f8c089c9f99d0baffe6ffff0909ea3f051e099e6fff25bfff17f9ffffc00c00c000000005140208303030000030c300005281084900ccc00db01f82424a839e00000000051201e00000f0000a2830180000906000c004841e0001e0060181e01814518092184f241ea3f781e319e6fff484a8e28c24cbf0450451571571572cb7df7c24246c6c6ffffffff295ef7ffff11333ffffff92dbfffe022a28abae2edfe04b25bffffc5d7ffe0a2ae6f831bfff37fe02e2ffff867ffffff8baffe6ffff04b7ffff82ffc7ffffff25bfff17f9ffff0000000000000002cb79e780000000003fffaeba295ef7ffff00000ff6dff92dbfffe00000000002edec000000ffbe85d7ffe000006f0000fba37fe00001fef001edffff8baffe6ffff0001febf801f81dfffff25bfff17f9fffff30f30c00c00c0000000003dbdb030303fff0c300000007f24eecccff6dff8000fabff98186000000001fb0d80ff3c00003d9e18000078c0f300069fd1d1fef799edffff8001ec035fffb49febffd1fb9dfffff000faf00f06fff04500011211211200b28a2824004848480ffaeba014a528fff102221f6c7f82493fde02082809240a1a4042212338e814556e08224250212fba12fe02424aa5045ecaabf828ab627eaf0424ce9b824a85caf6d70493f70558f5dbf30f30c00c00c002c051453dbdb0303000ff0c302814a50f24eeccc1f6c7f90923a9ff98186000024c49fb0d80330c0492949e18004a78c0f302569fd1d0aa5799ecaabf8924a44b4affb48ce9bfd0ab9caf6d72123a7125165db00004504504504500b2cb2c00242424240ffffff014a528fff011111ffe7f82493fde002200a28a0a1b600904933cfc14556e0208a258109fff12fe00a0aab5823feaabf828ab627eaf0092cfdb80aac3eaf6d70493f70558f5db00000000000000000b2cb2c00000000000ffffff014a528fff000001ffe7f82493fde00000000000a1b600000033cfc14556e00000258000fff12fe00000ab5801feaabf828ab627eaf0000cfdb800ac1eaf6d70493f70558f5dbffff30f30f30f3000000003ffdbdbdbd80ffffff0000000ffffeeee1ffe7f80003fdfff99fe186000001ff6fb633cfc00016ff9e60007ef6fff007fff5f4ab5fddfeaabf8000b603eafff6ccfdbff4afdeaf6d70003f7005875dbfff000000000000fc000003fc000000000000000f800000000f0000000000700000019e01f8000161c019c0e0000002c30001f9e61da7ef6fffed7f561600007ddfe001fd86001dbe079c00000056003de07003e00000b00770c1ffff30f30f30f3000b2cb2fffdbdbdbd80000000014a528000feeee00000002490001ff99fe18600a1b7ff6fb600000145401f9e6025fef60001281ff5f40007dc000000028a0024000ff6c00007f403c00000004900005008000fff000000000000fc000003fc000000000fffffff800000ffff00001ffe7ff0003fdf9e01f8000161c019c0e0033cfec3016ff9e61da7ef6000ed0156160ab5fdc00aaa05860b7d80a89c00cfdbd60afc0a86d4e003f7b05f051affffffffffffffffffffffffffffffffc0000000ffffff8000fffff0000007fff0001fffffffffffffffffffff00003fffc01fffffffffff000ff81ffffe0007fe0000007ffe01fc000fffe00007fe03e000000fff000ff078000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ff81ffffffffffe01ffe07ffffffc1f8fffffffffffffe1f8ffcffffffffff8f3efffffffffffffff00000003fffffffffc00000000000000000fffff00000000000001fffffffffe00001ffffff00000000001ffffe007fff0000001ffffe0007fe00000000000000000fffe00007fe03e0000000000000000000003f03f03f03ffffe38e38017d7d7d7ffe8a28a0000000000007777f924000000000000001fffffffe000adbfffaa80000000001fffe02bffa80000067fff9802ff400000000000000001fffc0001ff81f0000000000000000000003f03f03f03ffff1c71c7fd7d7d7d7ffd75d75ffffffffffff7777f6dbffffffffffe0001fffffe01ffeadbfff557fffffffe01ffe1fabff57ffffe67ffe67fafebffffffffffffffff1ffe3fff9fe7deffffffffffffffffffff03f03f03f03ffff000000017d7d7d7ffc0000000e739c06db07777f0001547ff8ff3c0001fffffe00000adbfff00003fc03e001ffe002bff000f07067ffe0002fe0198147f81f1e39e61ffe00381fe01e184e32ffffffffffffff000000000000000e38e380161616160000000000e739c00000777700000007ff800000000000001fe000adb00000003fc000000001e02b00000f00067e000002e00000007f8001e00001ffe00001fe01e000000fff000ff07800000300300303f03f186180e06c6c6d7d7d24920286319c024b03337749095436f8573c00001861fe01b600db6df502a0fc00e00007e1c0b5f428703007e7e60c0ee8998141f8070e19e60dbe2a3807e60e984e326df57f3f3bbfff81481481400054061863801616161600000000006319c049007777000000036f8a8014000a28a007e000adb00000000fc030100a80e02b00000704067e000002e00000001f8180e20001ffe00001fe01e0000006dfa803fc3c00000300300303f03f0410471c6c6c6d7d7c51455d77bdfffb6ff3337724b7ffb6ff57fe00001861fe0049e0db6df0555cfffcfe0007e038b5f1577fbe07e7e0738ee37ffff9ffe7efdfff0dbe15ff87e1ce7fffff6df57f3f3bbfff00300300303f03f000000006c6c6d7d7c00000007bdfce36f6333770001fd36ff57fe00001861fe000000db6df00000fff0fc0007e000b5f0007e3c07e7e0000ee01f99d1ffe7efdfff0dbe003f07e00e1e6fff6df57f3f3bbfff00000000000000079e7b8e36f6f6d61630c300007bdfce0000fff77db01f836ff003800000000007fb61edb6d8f0000fff00000000fc6b58c007e01e7e7fe006ef81e0181ffe00fc184ffffea3f7ffe3f9e6fff6df00e3f038cbf0000000030030030410061800006c6c6c5140492001ec600d20033324241d00db054e00000001860048c00301b051480c30240000603031b11236140060606306625f99d0186126cbff003614890061865e627f01b05303099fcf22122100081481428a798634b4b6d61630c30000001ec63624eef77db001800db528811010c20282e961e93498f00000c30d8410286c6b58c003629e5657e006ef81e01801866c6d584fb7fea097d7e3f9e627f01b5220331ac8f0000000030030030000410400006c6c6c0005145001ef780db0033300921f80db054e00000001860001200301b004140c3c260000600831b04537960060601086613ffff8186126cbff003601498060463ff27f01b05303099fcf0000000030030030000000000006c6c6c0000000001ef780db0033300001f80db054e00000001860000000301b000000c3c260000600031b00037960060600006601ffff8186126cbff003600098060061ff27f01b05303099fcf0000000000000002cb79e7bdbdb6f6f6ffff0c30001ef78000eefffff6c1f80db000e00000000002ededfb3d9bff3c00c3c00000006f7bdbf303781fd7d7fef7ffedffff8186006c1fffb7ffe89fd7fbfdff27f01b00303018fcf0450450000000002cb000000000000003ffc00000000007e0000000fc00000000f000022028a00028d80000000ff3c00003d80a2a86f031b000378000001fef06601ffe00001ec6c1f80001bc00001f861f803c000f0000f18f0608a00022122122100b28a2803db4b4b480ff0c3000000000db0eeee1f6c000000054004105010c20a1a4632192330c000002610442257ad2f300016a9494aa57ddec000000001200a00636cce80294abdc00000000050000810000450450000000002cb00003d8002424240fc0000d00a528e00e01111c001fe049300e022028a00028d81981c09330c28615480a2a86f0212000250154342aa504400001fd0c2a44800798128c09d42a84007243c09303a15100c900000000000000000b2cb2c03dbdbdbd80ffffff00000000000eeee1ffe000000000000000000000a1b66361b633cfc0000000000025fef6fff0000a9494ab5fddfe000000000000000636ccfc0294afde0000000000000000000fff045045045045fcb2cb2c00000000000ffffff0000000fff000001ffe0000003fc19e23f8a28b6bdb600000033cfc00016ffbeebfffef6fffed7e00000ab5fddfe00000000b7dbe000000cfc0000afde000000003f0005f700000004504504504500b2cb2c00242424240ffffff014a528fff011111ffe7f82493fde002200a28a0a1b600904933cfc14556e0208a258000fff007e00a0aab5801fe001f828ab603e070092cfdb80aac1e076c30493f7055870d9fff045045045045fcb2cb2c03dbdbdbd8000000006b5ad00000eeee0000000db600019e23f8a28b6bdb66361b60000128a801fbeebff80000000000a949400000000000025140000000636c00002940000000001b60004a00000000004504504504500b2cb2c00242424240ffffff014a528fff011111ffe7f82493fde002200a28a0a1b600904933cfc14556e0208a25fef6000ed0000a0aab5fdc015540028ab7d81500092cfdb80aafc1506e80493f7055f0a1cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000001ffffffff8000000007ffffe00000ffffffffffffc0000fc0fffffffff80038ffffffffffffffffffffffffffffffffffffffff0000000000ffffffffe0000000001fffffffffffffffffffffffffc000001ffffffffffffff0001ffffffffffffe000000000000000ffffffc07fffffe0000000000000000000ffffffffffffffffffffffc0000000000000000000000000000000000000000000001ffffffffffffffe00000000000000001fffffff800000000000000000000000000000000000000000000000000000000000000000000000003f03f03f03ffff1c71c7fc1c1c1c1ffc30c30ffe739c06db07777f6dbf54000000000001fffffe01ffe000fff003fffc03e001ffe1f80ff03ff07067ffe67fafebf9814000000000001ffe3ff81fe7def8400000000000000000abfabfabfabfffffffffffd61616160014514500000000000000000000000000000015555ffffffffffeadb0005540000000155fffffab0054000000000000000000000000000000000000000000000000000000000000000000003f03f03f03ffff1c71c7fc1c1c1c1ffc30c30ff18c63f924f7777f6dbeabfffffffe0001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e67ffe67fafebe67ebfffffffffff1ffe3fc79fe7dee7bfffffffffffffffff03f03f03f03ffff1c71c7fc1c1c1c1ffc30c30ff00000000007777f6dbe007ff8ff3c0001fffffe01ffe000fff003fc00000001ffe1f80ff03f000067ffe67fafebe00007f81f1e39e61ffe3fc01fe7dee00e32ffffffffffffffabfabfabfabfffffffffffc00000000000000000e739c06db0777706db0007ff8ff015555ffffffffffe00000000003fc03e155fffff8000000f07067e006702e0b000007f81f1e38001ffe3fc01fe7dee00000fffff0fffff00000000000003f03f0000071c0000001c1c00000c318c60e1246000770036a900380304000000007e0000e0000070000c03f01c0007e0380070030e0c07e7e0738ee3661891f8070e1862000e00c707e1ce662e320070313f3bb37f2a82a82a8abfabf79e7bffe0e0e0c016218610146319c024b04447049300000380338155545147e7fb6f4006d8a0150fc00e05557effc058814703067e006702e0b000001f8070e1984124e2ac01fe7dee0000000703e3f3bbc8000000000003f03f0000071c0000001c1c00000c3000031800900077003602803f03c6000000007e0000e0000070000c000c020007e038007003018207e7e0738ee3606629ffe7efde7b000e00c087e1ce619fff0070313f3bb37f00000000003f03f0000071c0000001c1c00000c3000000000000077003600003f03c6000000007e0000e0000070000c0000000007e038007003000007e7e0738ee3600001ffe7efde7b000e00c007e1ce600fff0070313f3bb37f2a82a82a8abfabf79e7bffc000000000000000007bdfce36f6ccc77db37f8003f03c0155545147e7fb6e00000000000fff0fc5557eff80000007e3de7e7fe73eefb7e0181ffe7efde00f24feaff7ffffffe6fff0070303f3bb03f000000000000000000000006c6c6c000051450007bde0036c0000000001f8000000380000000000000000db6d805550fff0fc0007e038000000000007e7e0738000000001ffe7e000000000003f07e1c0000fc000000e3f3800380000002a82a82a800079e789090020e0ca280861001ec600d200c440324180000000600140014500606c1209030a2840c3024145506f10832213615e5051e63689a5e0180000000007b204842897d1fb9de6000000001000003400cc0cc00000300328a0010448486c00005145000529e0036c0cc033d81218481ba14806606180062890209349805550aeb0fc0007803000000000000505006306612000014506c6ca00d207a84905018620003f903a12283190070000002a82a82a800079e7800000000000000000001ef780db00ccc036c1f8000000000140014500606c000000000000c3c26145506f00000003797fd1d1fef799edffff8000000000020484289fd1fb9dff0000000000000000000000000000000000000003dbd86c6c6fffc5145d69ef7fedb0000000001f8000000e000000000000001fb3d9bff7d7aebffe1e7f86f031b0453797fd1d1fef00001fffff451ec001ff00000009fd1f801ff000000003e8f00fc00000000030030030000410400006c6c6c0005145001ef780db0033300921f80db054e00000001860001200301b004140c3c260000000031b04537960000000006613ffff8000006cbff003601498000063ff03f01b05300019fc7f300000cc0cc0ccd0028a2803d84848480fc51450694a50edb00ccc036c0001240a81980780061943024632192334d528a96e186604a0212045251600000000799ec00000000019340020484280000039c000000240a0000660000000000030030030000410400006c6c6c0005145001ef780db0033300921f80db054e00000001860001200301b004140c3c26061982502120452516a9898aa504413555fa618a448b5700360149a98a843574ab01b0534c511ad50000000000000000000000003dbdbdbd80ffffff06b5ad0fff00000000000000000000000000000000006361b633cfd28a96ff9e61da7ef6fffed7e000000000000000000000000000000000000000000000000000000000000000000cf0cf0cf0cf00b2cb2c03fffffffc0ffffff07ffff8fff0ffff1ffe7f8fff3fde006601e79e0a1b663f1ff33cfd3cfd6e00000007ef6fffed7e000000007ddff555f800001dbf5763fecfdb80003df5702b1ff3f700077ac50000cf0cf0cf0cf00b2cb2c03fffffffc0ffffff07ffff8fff0ffff1ffe7f8fff3fde006601e79e0a1b663f1ff33cfd3cfd6ff9e61da000000000015616154a0000000005861480000063fecfdbd615000009001ff3f7b0a00020ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000ffffffff800000000000ffffff00000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000fffffffffffffffff00000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000fff000000fc00000003fc000003f00000f80070000f000e01fff8ff3c0001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e1ff81f1e39e61ffe3fc79fe7dee7be3200000000000000a80a80a80a80fffe38e38fe82828283fe8a28a3fe739cfedb7777706db0aa000000015555fffffffffff524fffaabffffffff55fffffd4ffabffffe67e006702e0b0660a000000000000000000000000000000000000000000000000000000000fff000000fc00000003fc000003f00000f80070000f000e01800700c20001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e1807e0e1c6191ffe3fc79fe7dee7b1cdffffffffffffff000000000000fff000000fc00000003fc000003f00000f80070000f000e01800000000001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e1800000000001ffe3fc79fe7dee7b000ffffffffffffffa80a80a80a80fffe38e38fe82828283fe8a28a3fe739cfedb7000000000007ff8ff3d5555fffffffffff524fffaabffffffff55fffffd4ffabffffe000000000000000007f81f1e39e61ffe3fc79fe7dee7b000ffffffffffffc000000000000000000000000000000000000000000000000000777706db0aa7ff8ff3c0001fffffe01ffe000fff003fc03fc1e00000000000000000000000000000000000000000000001ffe3fc7800000000000ffffff00000000000000000a80a80000038e000000282800000a280001ce0036888079207508038030415554514007fb601249200aaa0fff0fc55500fc14a02a87e3d8007f803c0f0780709f8070e186212402a071806108620000000000000003f3c03c03c000003f6186001ce0e0e0001cc30c003631801a481444704930aa4938ab3c0001e79e0001b60000ff8003f003f01c0007e0380070030182000000000000000000000000000012402a0707e1ce619000920a8e3f3bb340000000000a80a80000038e000000282800000a280001ce003600000000000003f03c615554514007fb601249200aaa0fff0fc55500fc14a02a87e3c000000000000000001ffe7efde7bf241ea3f781e319e6fff0000000000000000000000000000000000000000000000000000000000000000ccc77db37fac93fabfe1fffe79e007fb601ffff80fff0fff0fc00000000000000000007e7e0738ee3606629ffe7efde7bf241ea3f000000000fff920a8e0000003f00000000003f03f0000071c0000001c1c00000c3000031800900077003602803f03c6000000000000000000000000000000000007e038007003018207e7e0738ee3606629ffe7efde7b0000000007e1ce619fff0000003f3bb37fc00c000003c03c082001863030000e0e30c0030c8400c6481200c4403241a81240a8e1981860000512001b0d800f3c0a280d81e7806c07380cc36140505006308824066294506c9147b00000000781e319e6000000000c0c44c8000000000003f03f0000071c0000001c1c00000c3000031800900077003602803f03c6001e001f800607000703800c300c3024000780300070030182078780630ee3606629e786cfde7b2070430907818e619dbf0380c23c33b3770000000000000000000000000000000000000000000000000000ccc036c1f81240a8ff981860001d1201fb0d80ff3c3a283d8000000000000000001fd1d1fef799edfffff451ed935ff00000000000000000000000000000000000000003ff3ff3ff0007df7c0000fcfcfc000f3cf001ef780db00fff03fe1f81ff0fce000000000000000000000000000000001e7f86f073f0cf3797ff9f9fef7fffffffffe79edfffff000000007f9fbffffdbf000000fcf7fff70000003ff3ff3ff0007df7c0000fcfcfc000f3cf001ef780db00fff03fe1f81ff0fce61e007e000983806381c0330c130c148186604a06360cf25175616154a7ddff555fd86149dbf5743808c1256153df5792b1c0304b0a77ae5000ffffffffffff03fffffc03fffffffc0ffffff07ffff8fff0ffff1ffe7f8fff3fde00000000000000000000000000000001f9e61da7ef6fffed7f5616154a7ddff555fd86149dbf570000000056153df5792b000000b0a77ae5000ffffffffffff03fffffc03fffffffc0ffffff07ffff8fff0ffff1ffe7f8fff3fdf9e01f8000161c019c0e00cc302c3029000000000000000000000000000000000000000000000009c013024000000000000e00c0800000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80a80a80a80000e38e380282828280028a28a00e739c06db0888809241547ff8ff3d5554000001fe001524000aa803fc03e154001e05400a80f071980019805014198147f81f1e39e61ffe3fc79fe7dee7b1cd00000000000000fc0fc0fc0fc0000e38e3803e3e3e3e003cf3cf00e739c06db0ffff0fff1fe7ff8ff3c0001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e1807e0e1c6190000000000000000000000000000000000a80a80a80a80000e38e380282828280028a28a00e739c06db0888809241547ff8ff3d5554000001fe001524000aa803fc03e154001e05400a80f071980019805014198147f81f1e39e600000000000000000000fffffffffffffffc0fc0fc0fc0000e38e3803e3e3e3e003cf3cf00e739c06db0ffff0fff1fe7ff8ff3c0000000000000000000000000000000000000000000000000000000000000000000000000000001ffe3fc79fe7dee7b1cdffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e1807e0e1c6191ffe3fc79fe7dee7b1cdffffffffffffffc00c00c000000008208000303030000030c300008420004900ccc00db01f84900a8381ffe0000007e0001ff0000fc00fc00e07e000e01f003c070301fe001f01e0701e061f8070e186212402a071806108621cd920a8ec0c44cbf000000000fff00000003f00000003fc000000fc00001f00038000f0007006003803040001ffff8001ff0000ff8003f003f01c01ffe1f80ff03f0f8e001fe00f81e0e01e1807e0e1c6191ff03f071fe7dee7b1cdff8fceffffffffc00c00c000000008208000303030000030c300008420004900ccc00db01f84900a838000000000000000000000000000000000000000000000000000000000000000000000000000000f241ea3f781e319e6fff920a8ec0c44cbf0000000000000000000000000000000000000000000000000000000000000000000001fffffff807fff01ffff80fff0fff0fc7fffeff9fff3ff7fbe1fffe1ff9fe7e1fe79ffe7efde7bfff1ff3f7fffffffffffff8fceffffffff000000fff000000000fc0000003fc0000003f000003e0001c000f0003801801c00c081fe1ffe00079f801f8fc00f3c0f3c0d87fff8ff1fff3ff7fbe1f9f81ef1fe7e1fe79e786cfde7bdf81bc367f9fbffffdbffc0f0cfcf7fff7000000000000000000000000000000000000000000000000000000000000000000001ffe1ffe001f9f81ff8fc0ff3c3f3c3d9ffff9ff7ffffffffffff9f9fef7fffffffffe79edfffffdf81bc367f9fbffffdbffc0f0cfcf7fff7000fff00000000003f0000003fc0000000fc000007c0000e000f0001c00600e0030119e01f8000161c019c0e00cc302c30291f9e61da7ef6fffed7f5616154a7ddff555fd86149dbf579c01302456153df5792be00c08b0a77ae50000000000000000000000000000000000000000000000000000000000000000000019e01f8000161c019c0e00cc302c30291f9e61da7ef6fffed7f5616154a7ddff555fd86149dbf579c01302456153df5792be00c08b0a77ae5a80a80a80a80000000000028282828000000000000000000008888000000000000001555400000000001524000000000000015400000540000000019800000050000000000000000000e000000060002000000000000000000000428428428000a80000000011111100280000000000000000004440800000000000000a00145140000000a0092000000000000815000020a000000006018000021000000000000000000124000001800100000000000000000000000000000000000082080000000000000000000008420000000000000000004900000000000000018000000000000003000000000010000000008000000000000000000006000010000000000000000000000000920000c0040000112112000428428000000004848011110000000000000000002204400000000000000088092405000000090484000000000002085000084400000000505000008800000000000000000090800000500080000000000000000000000000000000000051402080000000000000000005281080000000000000002424000000000000005120000000000000a280000000090000000048000000000000000000014500090000000000000000000000004840002802000004500011211211200000000240048484800000000000000000102220000000000000002082809240000004221200000000000082240002120000000024240000440000000000000000004240000024004000000000000000000000000000000000002c051450000000000000000002814a500000000000000010920000000000000024c4800000000000492800000004a0000000250000000000000000000092400480000000000000000000000021200012010000000000000000000000000000000000003f000000000000700000000e001800000c020000000000000000000000cc3000002900000000000000000000000154a0000155400001480015000013024001500150928000c0800a00a24000045045045045000000000024242424000000000000000000111100000000000000002200a28a00000009049000000000000208a000109000000000a0a000022000000000000000000092000000a0020000000000000000000000000000000000000b2cb2c00000000000000000014a528000000000000000249000000000000000a1b60000000000014540000000258000000128000000000000000000028a002400000000000000000000000049000050080000000000000000000000000000000000000ffffff0000000fff000001ffe7f80003fde00000000000000000000033cfc00016e00000000000000000000000ab580000aaa00000b6000a80000cfdb800ac00a86d40003f70058051a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff007e00000000001fe001f80000003e0700000000000001e07003000000000070c1000000000000000e38e380000000000028a28a00000000000000000924000000000000000000001fe000000000aa80000000000001e00000a80000000001980001400000000000000000001c00000180100000000000000000000540540540540000000000000000000000000000000000000000000000000000000000aaaa0000000000000000000000000000aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186180e00000000001249202800000000000000049080000000000000000000001b60000000502a0000000000001c000042800000000060c0008800000000000000000002a000006008000000000000000000081481481400054000000000000000000000000000000004900000000000000000a8014000a28a00000000000000000000030100a800000000000040000000000000000000001800200000000000000000000000000a8000c0400000000000000000004100618000000000051404920000000000000002424000000000000000000000048c000000051480000000000003000011200000000006300024000000000000000000014800001804000000000000000000022122100081481400000000000000000000000000000003624000000000000000528011010c202800000000000000000000d84102800000000000280000000000000000000006c01400000000000000000000000005200030200000000000000000000000000242400000000000002940000000110000001e01200003000000000000000004824000000514000000000000000000000028280000000000000a28000000004800036028000000d8024000c14000030000000000000000000041040000000000000514500000000000000000920000000000000000000000012000000004140000000000000800004500000000001080012000000000000000000001400000402000000000000000000008a000221221221000000000000000000000000000000000db000000000000000054004105010c200000000000000000000261044200000000000160000000000000000000001200a00000000000000000000000000500008100000000000000000000000003d8002424240000000d00a528000e011100001fe049000e000000000000001981c09000028614000000000000000000015434200000000001fd0c2000000798120009d42000007243c09003a10000c9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010900012800000000002200aaa0000000240a8000000000000020a80140000000000850200008a08a08a08a00000000000000000000000000000000000000000000000000000000440145140000000000000000000000041140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dbdbdbd8000000006b5ad00000eeee0000000db600000000000000000006361b60000128a800000000000000000000a949400000000000025140000000636c00002940000000001b60004a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ef6000ed00000000007dc015540000001d81500000000000003c15002800000000070a040000000000000000000000000000000000000000e739c06db0000000001540000000000000000000000000000000003fc03e000000000000000f07000000000000019814000000000000000003800000018400000000000000000000000000000000000000016161616001451450000000000000000000000000000000000000000000000adb0005540000000000000002b00540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c60e1246000000000a9000000000000000000000000000000000003f01c000000000000000e0c00000000000006189000000000000000000700000006200000000000000000000000000000000000000020e0e0c01621861014000000000000000000000000000380000000000000014006d8a015000000000000004058814000000000000000000000000000001840000000000000000000000000e00000c80003003003000000041040000000000000000000000000000003330024800036c054000000186180004900000000000000000000000000000000000000000000000000000000000000000db015000000000000006d85400000000000000000000000000000000000000000000000000000318009000000000028000000000000000000000000000000000000c0200000000000000018200000000000000662800000000000000000080000001900000000000000000000000000000000000000009090020e0ca280861000000000000000000000000000060000000000000001209030a284000000000000010832210000000000000000000000000000007b00000000000000000000000001000003400cc0cc00000300328a00104000000000000000000000000000cc033d81200481ba14006606180062890200000000000000000000000000000000000000000000661200000000006ca00d207a84000000620003f903a10000190070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006008000000000000606010800000000018612000000000000000604000024000000003080008000000000000000000000000000909090000a28a00000000000000000000000000000000000000000000004024008280000000000000042408a000000000000000000000000000000000000000000000000000000000000000000f300000cc0cc0ccd0028a2800000000000000000000000000000ccc036c0001240a819807800619430240000000000000000000000000000000000000000000799ec00000000019340020484280000039c000000240a00006600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061982500000000000a9898aa50000000002618a40000000000000298a800004800000004c500010000f30f30f30f30034d34d00000000000000000000000000000000000000000000000619806186094248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f9e61da000000000015616154a0000000005861480000000000000561500000900000000b0a0002000000000000000000000000000000000000000000000000000000000000007ff8ff3c00000000000000000000000000000000000000000000000000000000000000000007f81f1e39e600000000000000000e320000000000000000000000000000000000000000000000000000000000000000777706db0aa000000000000000000000000000000000000000000000000000000000067e006702e0b0660a00000000000000000000000000000000000000000000003f03f03f03f0001c71c7001c1c1c1c0030c30c018c6301248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700c20000000000000000000000000000000000000000000000000000000000000000000007e0e1c619000000000000000001cd00000000000000000000000000000000000000000000000000000000000000008880792075080000000000000000000000000000000000000000000000000000000018007f803c0f07807080000000000000000000000000000000000000000003f3c03c03c000003f6186001ce0e0e0001cc30c003631801a4810000000000000000000000000000000000000000000000000000007e038007003018200000000000000000000000000000000000007e1ce6190000000003f3bb340000000000000000000000000000000000000000000000000000000000000000000000000000007e0000e0000070000c000c020000000000000000000000000000000000000000000000000e00c080000000000000703100000000000000000000000000000000000000000000000000000000000008800480500000000000000000000000000000000000000000000000000000000001818018c110481985000000000000000000000000000000000000000000000c00c000003c03c082001863030000e0e30c0030c8400c648120000000000000000000000000000000000000000000000000001e7806c07380cc3614000000000000000000000000000000000000781e319e6000000000c0c44c80000000000000000000000000000000000000000000000000000000000000000000000001e001f800607000703800c300c30240000000000000000000000000000000000000000000000207043090000000000000380c200000000000000c00c00c000008208000030303000030c300021080124000000000000000000000000000000000000000000000000001e18019078c0f30c8680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061e007e000983806381c0330c130c148000000000000000000000000000000000000000000000043808c120000000000001c0304000000000000000000000000000000000000000000000000000000000000000000000000000019e01f8000161c019c0e00cc302c3029000000000000000000000000000000000000000000000009c013024000000000000e00c080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe3fc79fe7dee7b1cd000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e1807e0e1c6190000000000000000000000000000000000000000000000fff000000fc00000003fc000003f00000f80070000f000e01800700c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e001c038601821184e32000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe0000007e0001ff0000fc00fc00e07e000e01f003c070301fe001f01e0701e061f8070e18620000000000000000000000000000000000000000000fff00000003f00000003fc000000fc00001f00038000f0007006003803040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000180001e00000f000300030180001006000c008041e0001e0060181e018600181021840000000000000000000000000000000000000000fff000000000fc0000003fc0000003f000003e0001c000f0003801801c00c080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff00000000003f0000003fc0000000fc000007c0000e000f0001c00600e00301000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff000000000000fc000003fc00000003f000000f800007000f0000e001807000c0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2a954aa20004020100804020153a9d4ea86d0f802010080402a25128948d951b600201008053a9d4ea7dae9e6b0e402010080402011c35532d44c34c6a0149a4d2694690cc020100804028e4723920d147b40020100805128944a2d9e8a670b8020100804020116b350acc4232c5401008040201008a59480649fd3a793c9e4f6c83d1f0020100804e8743a1d98e7563088020100804020110b14e0c437b0c3c0100804020100875846b609a912010080402010080434c033afcc2613098d7c625e85802010080402010aaf0babb2e2e824010080402010084572585c15ce801008040201008041cb72a2d80201008040201008049c525a804020105ad09ab3262c810010080402010081d62485811cc2010080402010080408af222b80201008040201008055a425600402010080402010080400ab28804020100aa880010080554a90080402a7540f8020153a994a0100a8948a30080544a150004029d4fa7872014ea71369a0080470994c0d402014aa5d2c514a804020149a50660100a4d2491008051c9047804028e46a30020144a2d142e00a25108743004022d42a10540100a0d04810080452803f80402013e1f8a27d3e00402793d9e802013c9e0ee01009d0ec7511004e873391c40201109c0de1e00804dc6d36004021d359a80201009a4d00100804346700804020133144ca6400804c2633105802613017cbc0100854ba5c09004025b2d164020108960ae0100804ac5500804020e2a00402010094c020100804a40100804024e289409e4e00804164d2602002012592892010081c9047008040246228040201021100201008048601008040242008040201208040201008000201008040201200040201008fc7c01008047a3c00804023b1d0e402011c0dc6c35008d06601008046431008040230178b80201168b0562a008045228138044c25008040224118880201108803e1e008043a1c0d80402010d06402180b85802010a8502612008042210078040201070340201008041801058281208008040e060280402010200c0201008040401008040200,bitsTable⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem rows1 : tab1.checkRows = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem masks1 : tab1.checkMasks = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem sound1 : tab1.Sound := ⟨rows1,masks1⟩
def i1_0 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179]
def t1_0 : List (List Nat) := [[33,20,16],[104,87,82],[161,154,104]]
def q1_0 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok1_0 : Verified tab1 i1_0 t1_0 q1_0 := ⟨by decide +kernel,by decide +kernel⟩
def i1_1 : List Nat := [723,722,721,720,719,718,717,716,715,714,713,712,711,710,709,708,707,706,705,704,703,702,701,700,699,698,697,696,695,694,693,692,691,690,689,688,687,686,685,684,683,682,681,680,679,678,677,676,675,674,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,657,656,655,654,653,652,651,650,649,648,647,646,645,644,643,642,641,640,639,638,637,636,635,634,633,632,631,630,629,628,627,626,625,624,623,622,621,620,619,618,617,616,615,614,613,612,611,610,609,608,607,606,605,604,603,602,601,600,599,598,597,596,595,594,593,592,591,590,589,588,587,586,585,584,583,582,581,580,579,578,577,576,575,574,573,572,571,570,569,568,567,566,565,564,563,562,561,560,559,558,557,556,555,554,553,552,551,550,549,548,547,546,545,544]
def t1_1 : List (List Nat) := [[655,518,430],[655,622,306],[649,371,306],[649,514,372],[649,514,432],[649,614,305],[643,372,310],[643,510,371],[643,510,431],[643,606,309],[614,396,305],[587,298,100],[587,298,242],[552,514,372],[552,514,432],[551,292,277],[551,396,305],[547,371,295],[547,510,295],[547,510,371],[547,510,431],[546,294,280]]
def q1_1 : List (List Nat) := [[547,510,371,295]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok1_1 : Verified tab1 i1_1 t1_1 q1_1 := ⟨by decide +kernel,by decide +kernel⟩
def i1_2 : List Nat := [543,542,541,540,539,538,537,536,535,534,533,532,531,530,529,528,527,526,525,524,523,522,521,520,519,518,517,516,515,514,513,512,511,510,509,508,507,506,505,504,503,502,501,500,499,498,497,496,495,494,493,492,491,490,489,488,487,486,485,484,483,482,481,480,479,478,477,476,475,474,473,472,471,470,469,468,467,466,465,464,463,462,461,460,459,458,457,456,455,454,453,452,451,450,449,448,447,446,445,444,443,442,441,440,439,438,437,436,435,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,401,400,399,398,397,396,395,394,393,392,391,390,389,388,387,386,385,384,383,382,381,380,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364]
def t1_2 : List (List Nat) := [[535,261,84],[535,261,211],[534,399,374],[534,499,305],[534,499,374],[534,499,399],[531,87,82],[531,115,82],[531,351,277],[531,351,306],[531,496,277],[531,496,306],[531,496,351],[528,350,280],[528,351,207],[528,493,280],[528,493,350],[515,381,316],[514,372,310],[510,371,295],[510,371,306],[510,393,306],[509,368,292],[509,368,305],[509,396,305],[508,367,303],[500,405,132],[499,399,374],[497,357,84],[497,357,298],[496,261,211],[496,326,211],[496,326,261],[496,351,277],[496,351,295],[496,351,306],[493,322,277],[493,350,280],[493,350,293],[484,216,206],[484,261,89],[484,295,234],[484,326,100],[484,326,115],[484,326,261],[484,343,132],[484,351,234],[484,351,295],[483,221,210],[483,323,258],[483,323,305],[468,333,232],[468,333,293],[467,332,206],[467,332,234],[467,332,292],[467,332,305],[467,396,206],[467,396,234],[467,396,305],[459,155,84],[457,113,83],[457,258,207],[457,323,207],[457,323,258],[457,323,305],[456,87,82],[456,115,82],[456,216,206],[456,322,206],[456,322,216],[456,322,306],[451,87,82],[451,115,82],[451,115,98],[451,154,115],[451,161,89],[451,161,154],[451,176,100],[451,176,115],[451,350,280],[451,350,293],[451,399,374],[450,104,87],[450,104,98],[450,258,216],[450,295,234],[450,351,234],[450,351,277],[450,351,295],[396,371,306],[393,368,305]]
def q1_2 : List (List Nat) := [[534,499,399,374],[531,496,351,277],[531,496,351,306],[528,493,350,280],[496,326,261,211],[484,351,295,234],[457,323,258,207],[456,322,216,206],[450,351,295,234]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok1_2 : Verified tab1 i1_2 t1_2 q1_2 := ⟨by decide +kernel,by decide +kernel⟩
def i1_3 : List Nat := [363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,346,345,344,343,342,341,340,339,338,337,336,335,334,333,332,331,330,329,328,327,326,325,324,323,322,321,320,319,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,285,284,283,282,281,280,279,278,277,276,275,274,273,272,271,270,269,268,267,266,265,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250,249,248,247,246,245,244,243,242,241,240,239,238,237,236,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,211,210,209,208,207,206,205,204,203,202,201,200,199,198,197,196,195,194,193,192,191,190,189,188,187,186,185,184]
def t1_3 : List (List Nat) := [[357,298,100],[357,298,242],[351,295,234],[332,292,277],[326,261,84],[326,261,211],[325,221,210],[323,258,207],[322,216,206]]
def q1_3 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok1_3 : Verified tab1 i1_3 t1_3 q1_3 := ⟨by decide +kernel,by decide +kernel⟩
def i1_4 : List Nat := [183,182,181,180]
def t1_4 : List (List Nat) := []
def q1_4 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok1_4 : Verified tab1 i1_4 t1_4 q1_4 := ⟨by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def indices1 := ((i1_0 ++ i1_1) ++ (i1_2 ++ (i1_3 ++ i1_4)))
def cs1_3 := ((t1_0 ++ t1_1) ++ (t1_2 ++ (t1_3 ++ t1_4)))
def cs1_4 := ((q1_0 ++ q1_1) ++ (q1_2 ++ (q1_3 ++ q1_4)))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem good1 : Verified tab1 indices1 cs1_3 cs1_4 := (Verified.pair (Verified.pair ok1_0 ok1_1) (Verified.pair ok1_2 (Verified.pair ok1_3 ok1_4)))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ix1 : firstList tab1.n = indices1 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all1_3 : tab1.allCliques 3 = cs1_3 := good1.three ix1
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all1_4 : tab1.allCliques 4 = cs1_4 := good1.four all1_3
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
def perm1 : List Nat := [595,4179,4627,651,4235,1099,8267,5131,8715,4739,5187,8771,602,4186,4634,714,4298,1610,12362,5642,12810,4802,5698,12866,665,4249,1113,8281,5145,8729,721,4305,1617,12369,5649,12817,1225,8393,1673,12425,9737,13321,5313,8897,5761,12929,9793,13377,4760,5208,8792,4816,5712,12880,5320,8904,5768,12936,9800,13384]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem enumeration1 : (List.range tab1.n).map tab1.get = enumerate perm5 perm1 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def tbl1 : Lists := ⟨cs1_3,cs1_4⟩
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
def tab2 : GraphTable := ⟨724,0x69111321a44350869109c21a4442d06910cc41a44171069110a61a44231869105461a4432a069108b81a4414e069111305a44350169109c05a4440d16910c445a44071169110265a44211969101465a4430a169108385a4404e169110b09a44330269105c09a4440ca6910c429a44070a69110169a44111a69100c69a44306269104389a4402e269110a0da4423036910540da44408b6910842da44050b6911014da44111369100c4da4420636910428da4402a36910ca11a4422c469105311a44308c69108331a4404cc6910c151a4410d469100b51a44205c69104271a44029c4d10a32134427084d10634134417104d10626134415184d105a8134414e04d10a30534427014d10234534407114d10226534405194d101a8534404e14d10630934417024d102329344070a4d102169344031a4d10198934402e24d10620d34415034d10222d344050b4d10214d34403134d10118d34402a34d105a1134414c44d101a3134404cc4d10195134402d44d101171344029c49909c2126417104990546126414e049909c0526407114990146526404e149905c09264070a49900c6926402e24990540d264050b49900c4d26402a34990531126404cc49900b51264029c68a11161a28429868a0d181a28266068a0ca81a2816a068a08b81a2814e068a11065a28409968a0d085a28262168a0c285a2806a168a08385a2804e168a10869a28405a68a0c889a28162268a0c189a28066268a04389a2802e268a1084da28405368a0888da28142368a0818da28046368a0428da2802a368a0c851a28305468a08871a28141c68a08171a28045c68a04271a28029c4ca0a16132818984ca0998132816a04ca0538132828194ca0226532826214ca01a8532804e14ca06069328085a4ca0588932806624ca00b8932818134ca0214d32814234ca0118d32802a34ca0585132806544ca05071328045c4ca00a7194842986520ca8194822e06520538194840996520c28594820e165201385948405a6520c18994810e265200b8994840536520818d94810a365200a8d948305465208171948109c65200a70b4818982d205a80b4814e02d202264b4806a12d201384b48085a2d201988b4802e22d20214cb4804632d200a8cb4806542d201170b48029c45a08c61168151845a08b8116814e045a08465168051945a0838516804e145a04469168031a45a0438916802e245a0444d168031345a0428d16802a345a0435116802d445a04271168029c29a05460a6814e029a01464a6804e129a00c68a6802e229a00c4ca6802a329a00b50a68029c48b0998122c16a048b0538122c262148b01a8522c04e148b0588922c066248b00b8922c142348b0118d22c02a348b0507122c045c48b00a7114c22e04530538114c20e14530138514c10e245300b8914c10a345300a8d14c109c45300a70a4c14e029301384a4c02e229300a8ca4c029c69031305a40b50169029c05a40c2c26902cc09a40970269030329a40b10a69021c29a40c28369028c0da4095036903022da40a10b6902142da40c0536902444da4083136902ca11a40a2c469025311a40b08c69028331a4084cc6902c151a4090d469020b51a40a05c69024271a40829c4d02a305340a7014d02630934097024d022329340870a4d02620d34095034d02222d340850b4d02214d34083134d025a1134094c44d021a3134084cc4d02195134082d44d021171340829c49829c05260970249821c2926095034982142d26083134982531126084cc49820b51260829c68231065a08b42168229885a08c21a68230169a08b22268225889a08b06268221989a08c2136823014da08a2236822508da08a0636822118da0890a368220a8da08b2146822c151a08a21c68225071a08a05c68221171a08909c68220a71308a8194c229885308981a4c22216930896224c22198930898134c22214d30894234c22118d30882a34c22585130886544c225071308845c4c220a71848c0996122c285848a0e161230169848b0626122438984882e26123014d848a0636122428d84882a36122c151848a05c61224271848829c0d22226434886a10d221384348885a0d22198834882e20d22214c34884630d220a8c34886540d221170348829c41a28465068a0e141a24469068831a41a2438906882e241a2444d068831341a2428d06882a341a2435106882d441a24271068829c09a2146426884e109a20c6826882e209a20c4c26882a309a20b50268829c4832988520c96224832198920c94234832118d20c82a34832507120c845c48320a7104ca0e14132438904c82e24132428d04c82a34132427104c829c0932138424c82e209320a8c24c829c6885110da2142836885102da21408b6885084da2140536884d111a2126446884ca11a21168468848b11a2114c46884d031a21260c6884c231a21068c68848331a2104cc6884c851a2116146884c151a21065468844351a2102d468848871a21141c68848171a21045c68844271a21029c4c84a10d32118834c84a02d321088b4c84604d32108534c84991132116844c845311321260c4c841a3132104cc4c84585132106544c840b51321141c4c841171321029c65050a0d941408b6505014d941328465048b1194114c46504c23194120cc6504133194130546504435194102d465048171941109c65040a70b4118832d04222cb4108532d045a10b4114c42d041a30b4104cc2d041950b4102d42d041170b41029c45848c0d16115034584842d161050b4584444d161031345848b1116114c44584833116104cc4584435116102d445844271161029c2984540ca61050b29840c4ca6114c429841330a6102d429840a71a05440b6815084da0540536814d031a05260c6814c851a0516146814c151a05065468148871a05141c68148171a05045c68144271a05029c4c14a02d30518134c14214d305260c4c14585130506544c145071305045c4c140a71845408b6115014d845308c6114833184530546114435184502d461148171845109c61140a70345088b0d14214c345068c0d14133034506540d140b50345045c0d140a71065210b4194444d06503134194833106510d441940b51065109c41940a70265050b09940c4c26504cc09940b50265029c6425084d90940536424c851909305464248871909141c64248171909045c64244271909029c2c24604cb0908532c245850b0906542c245070b09045c2c240a71829405360a4c151829205c60a44271829029c0ca4214c32906540ca41170329029c21a4444c869031321a4435086902d421a44270869029c05a40c4c16902d405a40a7110d22234434508d10d20634434118d10d10a344340a8d10d221c4434507110d205c4434117110d109c44340a70a0d14232834118ca0d02a328345070a0d045c28340a7102d206340b4428d02d02a340b4817102d109c40b40a7022d046308b40a8c22d045c08b40a7084d10a321340a8c84d109c21340a7014d02a305340a71221a64448865a1122194c448869831221868c4886133122196144886195122182d448865071221845c48860a71141a2c445065311141a0cc4506133114190d445060b51141909c45060a70a4194c429061330a4182d429060a71205a60c48165851205865448165071205845c48160a71045a0cc4116435104582d441164271045829c0916133024582d409160a71109a21c44265071109a05c44261171109909c44260a70a09941c28261170a09829c40a68171029909c40a60a70229845c08a60a70849909c21260a70149829c,0x920920920920000a8a8a8a800eeee0c0c0c0c000c63180444404920cccc0aa3ffc7f9e92490002aa803f098600059804880920b302a3f1f3bf000000fc003800700fc0387000e060181c18c03042309f81c71997fffffffffffffda4da4da49209203a3afaa8a877feee8e8e8c0c052bd8c666446da455fccfe9bffafffdb492480faaa1fedd60601f8c6c88da43f33e9feffffa28a005d2c3c907a85d73f7a806c741d0d9ef03c633ccbaffb7ffb7faffbefebf7ffb6fb6da4da4da4003f3a3a3a07777fafae8e8e802d4a5776660fb6055553fc36d8aaffb6d3690338e8b7fd74740aa57cccfb61557fcb657ffebaa281434bed233a1455bfea8257c9f44bffa157395e28ad93eb86d8ab965e2b3be00e00000000000c0c000000088000b0b0000000a50000770000e00aa0003024005008e00000030000200e0000060007000e00c00302010228c30000a24036c0230a28124c009058161214fa157395f4509494bc8050241094293ffffb6fb6fb6fb6000000000000000fffafafafa0000007f7770000000000000000000ff7dbed80000000ff7d7d00007eee00000000000003fffaeba00003fdb000000007fba007ec00000fe80780000000000000000000000000fffe00e00e00e00ffc0c0c0c0f8888ffb0b0b0b0fd294a7f7770000faaaa003c927540fc703803cc30348f65858754a7eee000eaa80349a83aff0c30ebc93fdb000eba806f30da7ec01b40fe8078001d7406c0079275069a1d0c0fff000000000000ff00000000f0000ff00000000f80000780007000f0000c038006010fc703803cc30348f65858754a7eee000eaa80349a830fc0000c38027004c0c30246f30da7ec01b40ac2a782a186126c1470060469a184c4dbfdbfdbfffffffa8a8a8a800222e0ebebebffffc631807ffffc920cccc0aa093c7f9edb7ffffeaa80070dd7fffd9807fff920b302a071f3bfaebafffc003ffff00fc0387abfe07ff81c18fff07e309f81c7199127fff8fffffff1b61b6dbfdbfdbf3a3afaa8a8003224a4aebebeb52bd8c777ffeda400fcc0e802487e71b6df6fcfaaa0121d75f59f8c7fffda43f30e812fdd728aaeb5d2c3edffa80c30932ab6c7ffd0d8afafc7f3cc1864b6bf80487982f6196f240240240000000f0f0f00000ccc001414140000f7bc00111800000aaf000036c0560024800003f0003802280007e001300000fc000381c000514500ff6c024c000aeb000540fc0b001f800ac01c0015d607e006d856071c158e00001b61b61b61b6003f3a3a3a00000004a4a4a4a02d4a5077770fb6000000000000000030d86d8338e8000925250aa57eeefb600000000000500a28a143498db33a00000108a257edf400052957b8000000000000000000000000e49e49240240240fffff0f0f0ffcccb5b5141414fffdef071110e000aaaa303fdb1548e4920903ff3c3ece28a0a7fef7222e00eaab03edaa28d75514fffd90c923028a924d54ff5a561b5452957b80051496d407fb1527da852d00490490000000003f3f0000007700005050000005ac000088007e0055000f01b00281804920900ff3c1ec028a0a1fef02220002aa801eca80014500051b001206f05143601546f02400940053f082a0a29b24143602863ca0a644fffe49e49e49e49fffffffffffffffffb5b5b5b5ffffff80000000000000003fff8000fcf27927ffffffff6dadaffff8000000000003fe003aff5d75ffffc000000000006f75ff80000000000000000000000007ff8007e000000fff049049049049ff3f3f3f3ff7777ff05050505fad6b5f8888fffff5555fffb6deabffcf27927ffffffff6dadaffff8000000000003fe0030fc5145d7b6e724fffd757fef75ff80000000ad7f80001aebf800076deaffe01af00927927927927fffababababff00000fffffffffffffffffffffffff00000000000000092493ffeaabfc00fffffffffffffffff00000000003ffffffffffffffffff000007fffffffffe000ffffffc0000000000000000000000000240240249279270a0a0aabab222e0e8e8e8fffff7bdffe667fedbfcccc0aa001c01820049249c0aaac70dd7fffffffecffdbfb302a07030bfa28a3fff6dfc93fabfc0387abffff4fd7c18fffffff09f81c71990038188e33ffff6d86d86d86d80005454545400eeee03c3c3c3f00318c70000000000000000036dc00006db6c00155403f0679f8026700000000000003f00000f3cf3f036dc000000000000fff1f80000000000000000000000006db8007e00000000000002402402400000a0a0a003220000e8e8e8003def0066601b600fcc0e800000000001009000828121d74741fef0ccc1b63f30e8000003000a280c0d881210a0c30932a86f24894d8afa3f73bcc0000000000000000000000fdbfdbfdb6d86d8f5f5f55454fffeeb0b0fc3c3ca53c63111801240aaf00fc24db561cffb6db63f5553feff9e1e7e631300240fc03c3edc32bc30f3cae4d824c054aeb3f7ffcff0b029f9e0a0310801451b494049b5677dcd469001b01b01b0000000505050000333000303030000084200199801240fff00fc09207e1c0036db60055507e001e1e006300000000000006c00000c30c00092036c054fff3f003c03000000000f0300001e79b00001247e70c01e600fffffffdbfdbfdbfffff5f5f5fffff00b0b0b0b005294a071110e490aaaa3fc492154ffffeff6fff7d7fff65858754a7222e49eaabff49abca030c30284910c923528a9bef30da5a56bb5f00000000000000000092153e9ae00001ff1ff01b01b01b3f3f050505773334f4f0303035ac210ff999fe49fffffffdb24ffff1ffeff6cff7d5ff165858154a02220492aa8fd48a9d43cf0c351b277edef5fffffa3304a0240a94bac2a086af861224b5b64fffa8a7844dfff1ff1ff1ff1ffff3f3f3f3ff7777ff4f4f4f4ffad6b5fffffffffffffffffb6dfffffffffffffffffff00000000000000000000000000035fcf3cfd7b6ffffffffffff800000000000000000000000000000076dfff800000000001ff1ff1ff1ff003f3f3f3f07777004f4f4f4f02d6b587fff8fff0ffff3fc36d9fef038fc7fc33cfcb709a7a78ab5ffffffffffffcb7ffc500f3cf1436d8ffb3f3cfdb90cf25ffffffff53d5ffffe79edffff86d9fb97fe7bff920920920920fffa8a8a8a8ffeeeefc0c0c0c0ffc6318fc4447c927ccccfaac000000092493ffeaabffff98607fd98fc88f927b33eac00003fffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000ff8ff8ff8ff8ffffcfcfcfcffeeeef0000000000000000000000000000000000000000fffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000920920000000a8a8000ee000000c0c000018c000440024000cc02801c0182004924800aaa07e006060018c00880240330287030bfa28a00ff6c3c907a8fff3f7a80fc741d1f9ef03c633cdf81c719900000000000000fc0fc0fc0ff8ff8f0f0f0fcfccccee3c3c3c3f00318c703bbb836d8333305536dc7f9effffffe3ffff3fe679f80267037706d84cc153f1f380f3cf00036c07fc0fc03f070fc01c1f078386000000000000000006d87e771cc00000070070070070000303030300111103f3f3f3f0039ce703bbb836d833330553ffc7f9e00003fe0003f00e00000000000000000000000000000ffffc003fe07fc0fc03f0700000000000000000000000000000007fc7e700000000e00e00fc0fc0fc0c0c0f0f0f088cccb0b0fc3c3ca53c63777bbffdbaaf33fd64db57fffffe3f03ff3c3ecff9e1e7e637f77fdbfccfd7edffe8c30000a24036c06f0a28364c0090581612140a0310833451b495fc805064109469703f03f03f0070070f0f0f030333311ffffff3f3ffffe73fffbbffdbfff33fd7fffffff007e3f000f3c06c001e1e0063007701b00cc146c3cfcfff000f3f037e06f0f3c36003c0300e060610f031cc33e79b7ffffe07860c33e6ff000e00e00e00e0000c0c0c0c00888800b0b0b0b005294a077770fff0aaaa3fc492154ffc703803cc30348f65858754a7eeefffeaabff49abc000000000000000000000000000000000000000000000000000000000000000000001ff1ff03f03f03f3f3f0f0f0f77333ffffffffffffffffffffffffffffffffffffffff1c703800cc30148165858154a0eee1ff2aa8fd48a9f0fc0000c38027004c0c302423304a26c9e94bac2a7beaf86126df5f0060428a784dd00000003f03f03f00000f0f0f003330000ffffff003fff807ff81ff00fff0fc0ff87e70001c0fc00c3c131fffff9fff8fff1ff3ffcfdfefdc3000fff0c0fc81f90f0c3c9b3ff6fa7e9edebfffffffffffffffff81f879bef7fffffff1ff1ff1ff1ffff3f3f3f3ff7777ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff1ff1ff1ff003f3f3f3f0777700ffffffff07ffff87fff8fff0ffff3fc7ff9fef038fc7fc33cfcb7fffffffffffffffffffffffffffcf03ffff3c7fd8ffb3f3cfdbfffffffffffffffffffffffffffffff8ff9fbffffffff920920920920000a8a8a8a800eeee0c0c0c0c000c63180444404920cccc0aa3ffc7f9e92490002aa803f098600059804880920b302a3f1f3bf000000fc003800700fc0387000e060181c18c03042309f81c719900000000000000ff8ff8ff8ff8000fcfcfcfc00eeee0ffffffff00fffff07fff87ff8ffff0ff3ffc7f9effffc003ffc03f0ffff807ff07ff0ff8ffc3f3f1f3800000000000000000000000000000000000000000000000000000000000000000000ffffffffffff000ffffffff00ffff0ffffffff00fffff07fff87ff8ffff0ff3ffc7f9e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0fc0fc0000000f0f0f00000ccc00fcfcfc0000f7bc007ff807fc0fff00fc36c07e1cff800003f000380ff80007e007f00fc0fc03c381c300f3cf00036c07fc0fc03f070fc01c1f0783863fcfbdcf607e38e66ed87e771cdfffffffffffff000000ffffff0000fff00ffffff0000fffe007ff807fc0fff00fc3fe07e1c00003fe0003f00e00007f800f800f007003c0c0e0c40ffffc003fe07fc0fc03f070fff1f9fe7e3e73fcfbdcf607e38e66ffc7e77fffffffe00e00000000000c0c000000088000b0b0000000a50000770007e00aa000f024005018e00000030000200e0000060007000e00c00302010228c30000a24036c06f0a28364c009058161214fa3f73bff451b495fc8050641094697ffffff000000000ffff000000ff000ffff000000ffc0007f8007e00ff000f03f007818007e3f000f3c06c007e7e01ef00ff03f03fc3c6c3cfcfff000f3f037e06f0f3c367ffcff7fffffffff3f7ffffe79b7ffffe07867dffe6ff000000000ffffff000000ffff000ff000000ffff0001ff8007f803f000ff03c01f81e3007ffffc0fffc7f007fff81ff80ff03f03fc3c7e3cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000ff00000000f0000ff00000000f80000780007000f0000c0380060101c703800cc30148165858154a0eee1ff2aa8fd48a9f0fc0000c38027004c0c30246f30da7edffb5fac2a7beaf86126df5f0060469af84dd000000fffffffff0000ffffff00fff0000ffffff003fff807ff81ff00fff0fc0ff87e71ffffffcffffdff1fffff9fff8fff1ff3ffcfdfefdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffff00ffffffff0ffff00ffffffff07ffff87fff8fff0ffff3fc7ff9feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6df6df6df6dfffffffffffffffffff3f3f3f3fffffffffbbbbffffffffffffffffffff6db6fffffffffff679fffffffb77ffffffffffffffc0ffffffffffc7ffffffffff8fffff9fffffff3fffbffffffffffffffffffffffffff000000000000000a8a8a8a800eeee00000000000c63180000004920cccc0aa3ffc7f9e00000002aa803f000000059800000920b302a3f1f380000000fc000000700fc0380000e000181c18003002309f81c71997fffffffffffff484484484000920a8a8a8a800eeee028282800c0c63180222044920cccc0aa3ffc7f9e49002482aa803f045006059802408920b302a3f1f380a28a00fc000490700fc0380a80e014181c18303022309f81c71997fffffffffffff25b25b25b6df6dffffffffffffffff1717173f3fffffff999bbfffffffffffffffffff24b6db7ffffffff229f9fffff9377fffffffffffffc05d75ffffffc36fffffffff857fff8bffffff0fff9ffffffffffffffffffffffffff000000000000000fafafaa8a8fffee0000000000f7bd8c000006da4fffccfebfffffff00000003faaa3fe0000007f8c0000da4ff33ebffffc0000000ff6c00007a8fff3f0000fc001d1f9e003c033cdffffffffffffffffffffff2122120004844843a3afaa8a877fee121200282852bd8c110226da455fccfe9bffafff20241210faaa1fe2014141f8c1044da43f33e9feffc04920285d2c02427a85d73f04286c089d0d9e0a3c133ccbaffb7ffb7faffbefebf7f04904925b25b25b3f3fffffff77fff05051717175affff88999ffff55fffffdbffafff0492c96cffffdff028b8b9fff8333fff3ffffdfeffc01455d75dbfc12dfff5d7ff81576f837fedff05ff8fffebaffb7ffb7faffbefebf7f0000000000000003f3ffafafa77fff00000000005afdef000007fb655fffffdbffafff00000000ffbe9ff0000001fef0000fb63ffffdfeffc00000005dbd80007fa5d7ff80006f001f4dff003f03bfebaffb7ffb7faffbefebf7fe00e00000000000000000000000000b0b0000000000000770007e0000000f000000018e00000000000000e0000000007000e00000300000228c30000000036c06f0000364c000058160014fa3f73bfe001b015f80000600080617049000212212212003f3a3a3a07777050012121202d4a5081110fb6055553fc36d8aaf04108848338e8b70209090aa50222fb61557fcb657c01404921434810933a1455b811225025f44bf04950b95e28ad93eb86d8ab965e2b3be00e000000000003f00c0c0c070888b0b000000058294a770000e0050aaa3018922548e0000000cc30148e00000154a7000e002aab0148aa28c30000498936c0230492924c004a58160954fa157395e9249254bb1225228a89253000049049049049003f3f3f3f07777000505050502d6b5808888fff055553fc36d8aaf0082412433cfcb70082828ab58111fff1557fcb657c00051451436c024b3f1455b804525813fe4bf015587d5e28ad93eb86d8ab965e2b3b000000000000000003f3f3f3f07777000000000002d6b5800000fff055553fc36d8aaf0000000033cfcb70000000ab58000fff1557fcb657c00000001436c00033f1455b800025801fe4bf001583d5e28ad93eb86d8ab965e2b3bfffe00e00e00e00000000000000000ffb0b0b0b00000007f7770fff000003fc000000ffc7038000000000f6585800007eeefff0003fc0003faff0c3000003fdb33f0001bef30007edfe01ffe95fbd5e000d81eb800003800e031bfff000000000000ff00000000f0000ff00000000f80000780000000f00000038006000fc703803cc30348f65858754a7eeefffeaabff49abf0fc0000c3802700000c30006f30da7edffb5fac007bc0f86006de1f0060069af80d9fffe00e00e00e00003f3f3f3f07777ffb0b0b0b002d6b5ff77700000555500036d8aa0fc70380033cfcb7f658580ab5feee000155400b6543aff0c301436ffdb000145406f3025fec004a0fe807800028a0120006d8a816502820fff000000000000ff00000000f0000ff00000000f80000780000ffff00003ff800600ffc703803cc30348f65858754a7eee000eaa80349a830fc0000c380270033fc301bef30da7ec01b40ac15f8151860dec0a700603e9a183c2fffffffffffffffffffffffffffffffffffffffffffffffffff8000fffff003fffffe0fffffffffffffffffffffffffffff000fffc03fffc3fffffffffffffff800fffc07fffffffe01fe0ffc07c001ffe07e007ffff87ff1f8e0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000fffc03fffc3fffffffffffffffffffffffffffffffe01fe0fffffc3f1fffffe1e7ffffffff1ffe6fffffffffffffff000000000000000ffffffffff0000007ffff8000000000000000000fffffffc0000000ffffff80007fff00000000000003fffffff00003fff800000007fff007fe00000ffc07c00000000000000000000000006df6df6df6dffffa8a8a8a800000003f3f3f3fffc631803bbbfc9200000000000000006db6fffeaa80000679fffd980377f920000000000000fffffffc0007fff00000000fffe01ff800003ff03e00000000000000000000000006df6df6df6dffff57575757fffffff3f3f3f3fff39ce7fbbbbfb6dffffffffffffffff6db6fffd557ffff679fffa67fb77f6dfffffffffffc0ffffff03ffc7ff8fffffff8fff1f9fe7ffff3fcfbdfffffffffffffffffffffffff6df6df6df6dffff0000000000eeee03f3f3f3fff0000003bbbf8000cccc0aa3ffc7f9e6db6fffc00003f0679fff8000377f000b302a3f1f380ffffff000007ff800fc0380fff001fe01c183fc03c309f81c71997fffffffffffff01b01b01b6df6df52525200a8222e00303033f3f318c0c199bba484cccc0aa093c7f9e0036db7d502a070001f9fa60c1377484b302a071f3800c30ff036c036f8a8fc038003f1c0be51c180fcc1d309f81c7199127fff8fffffff01b01b01b6df6df0505055757333ff0303033f3f084273999bb925bfffffffc93fffff0036db7c0555c7f001f9f8073937725bfffffc7fffc00c30ff0093c36f857fffff803f038be2ffff0fc39cfffffffffff927fff8fffffff01b01b01b6df6df0000000000333ee0303033f3f000000199bb8000fffccfe893fffff0036db7c000007e001f9f80001377000ff33e87fffc00c30ff0000036f800fff3f003f000be01f9e0fc01c3cdffffffff927fff8fffffff000000000000000f0f0f00000000000000000000f7bc00199800000fff000000007e0000000003f0000000000007e001300000fc000001c000000000ff6c036c000fff000000fc0b001f800fc01c001ffe07e000007e001c1f8e000000001b01b01b050500525200322000003030308406300199921200fcc0e802487e70000c06c0514812000181806303332123f30e812fdc00000c30091800d8520c30900030303624d8a00c30cbcc1864b6bf80487982f6196fc09c090002402403030f00000330cca1a100141452bc0011180000000f00f0091b0618c0120900f00006cc00a0a1e0013000003c03006cc2288610145d2c024c0000c33648146c0b000d940ac01c000187b37401230660cc81e7000000001b01b01b000005050500333000003030300021080199804900fff0fc02487e70000c06c0041413000181801083330493ffcfc12fdc00000c30002400d8050c3c98003008360adeb00c08c7fe1864b6bf80487982f6196f00000001b01b01b000000000000333000003030300000000199800000fff0fc02487e70000c06c0000013000181800003330003ffcfc12fdc00000c30000000d8000c3c980030003600deb00c00c3fe1864b6bf80487982f6196f0000000000000003f3ff0f0f00000000000000005afdef77199fe0000fff00000007e000000000ff3c0000000001fef7333e003ffc0000fc000000005dbdb6cdef00c3c000006f5b760de0faff7fbfe1860361f80007800f018670490490000000003f3f0000007700005050000005ac000000007e0000000f01b00001804920900ff3c1ec028a0a1fef03330003ffc01ecfc0014500051b000006f00003601546f03600de0003f0c3f0001b361e3600063cf006661b6000c09c09c09003f303030003334a00a1a1a102d4a5071110e00000000fc024800718607024330c0131450d08aa57222e000000fc1201d2280861143490c923000009a221255a56000b52957b800000480a0004801820601080490490000000003f3f0000007700005050000005ac000700888e00a0555301b0042a804920900ff3c1ec028a0a1fef02220002aa801eca80014500051b02604a308615201546f02400940a8550800f0c292401b6042a3ca10a41000000000000000003f3f3f3f00000000000000002d6b5877770fff0000000000000000000000033cfc000000000ab5feeefff0000000000000000001436d8db33f00000000025fedfe0005295fbc000000000000000000000000fff049049049049ff3f3f3f3ff7777ff05050505fad6b5800000fff000003ffb6d800ffcf27927ffffffff6dadafffffeeefffeaabffffabf0fc5145d7b6c00033f0001bef75fffedffb5f0015fbc00000dede076d803ffae03d8000049049049049003f3f3f3f07777000505050502d6b5808888fff055553fc36d8aaf0082412433cfcb70082828ab58000fff0003fcb603c00051451436c024b3f1455b804525801fe01f015583c0e28ad81e186d8ab960e2b19fff049049049049ff3f3f3f3ff7777ff05050505fad6b58777700000aaaa003b6d9540fcf27927ffffffff6dadaffff8000000000003fe0030fc5145d7b6d8db00028a806f75ff800000005280000005140000076d9507e005000000049049049049003f3f3f3f07777000505050502d6b5808888fff055553fc36d8aaf0082412433cfcb70082828ab5feee000eaa800b7a8000051451436c024b3f1455b804525fec01b400155f82a028adec1406d8ab97a02bc4ffffffffffffffffffffffffffffffffffffffffffffff80000000000000003fff8000fffffffffffffffffffffffff8000000000003fe003fffffffffffc000000000007fffff80000000000000000000000007ff8007e000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000003fe003fffffffffffffffffffffffffffff80000000ffff80001ffff80007ffffffe01ff00fffffffffffffffffffffffff00000fffffffffffffffffffffffff000000000000000ffffffffffffc00fffffffffffffffff00000000003ffffffffffffffffff000007fffffffffe000ffffffc000000000000000000000000007007007007fff03030303ffeeee03f3f3f3fff39ce7fbbbbfb6dfcccc0aa0000000000003ffc003fff0679fffa67fb77f6dfb302a0000000ffffff03ffc7ff8fffc0380fff1f9fe7fc183fcfbdf080000000000000000000000007007007007fff03030303ff1111f3f3f3f3fff39ce7fbbbbfb6df3333f55ffffffff00003ffc003fc0f679fffa67fb77f6df4cfd5fffffc0ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf7ffffffffffffffffffffff007007007007fff03030303ff000003f3f3f3fff39ce7fbbbbfb6df00000003ffc7f9e00003ffc003fc00679fffa67fb77f6df000003f1f380ffffff03ffc7ff8ff000000fff1f9fe7e0003fcfbdc01f81c71997fffffffffffff0000000000000000000000000eeee03f3f3f3f0039ce7000000000000000003ffc00000000000000003f0679f8026700000000000003f00000ffffff03ffc000000000000fff1f80000000000000000000000007ff8007e00000000000000000700700000003031110e0000003f3f0000738003b801b3330c54801c01820000001c0000c0e001f9f8073807701b4c314870308000003f0001c00380303f07003f0380e063860fc39ccc5f81c71990038188e33ffff9039039030006d8a1a1a10054222e02828283f00318c701998012400000000001c7e1c92001b62a015070451f802670130024000000071c300a28a3f036dc36c054000000abf1f8b02800000000000000000000003fe70fcc00000000000000070070000000303000110000003f3f0000738003b801b0003301401f81e30000001c0000c01001f9f8073807701b00cc147e3cc000003f0001c003803000c0803f0380e060610fc39cc33ffffffff8038188e33ffff0000000000070070000000303000000000003f3f0000738003b801b0000000001f81e30000001c0000c00001f9f8073807701b0000007e3cc000003f0001c00380300000003f0380e060000fc39cc01ffffffff8038188e33ffff0000000000000000000000000333eee8e8e83f3ff7bc73800000000fff00fc001f800000000000000007edd1f9ffe738000000fc03c07e003fa28a3fff6dc000000fff3f7abfff80001f9e0fc39cc01ffffffe00038000e01fff801b01b01b0000000505050000333000000000000000000199801240fff00fc00007e1c0036db60055507e001f9f807380000000000007e00000000000000036c054fff3f003f03800000000fc380001ffff80000007e70e01ff000240240009039030a0a00a1a1003220000e82828003c6366019ec0900f000c000001e30048240c0a284121d14141e636033c093c00c0003cc3000a280c0db481ea10c30932a86f50742d8a0a03108000000001f8000188032000701b01b01b0000000505050000333004c4c000303528010911801240aaf00fc1204d61c0036db60055507e001e1e006300000000000006c001430c0035120424c054aeb3f003c03000000000a030c401451b36a0240d670c0146680000000000000000000000000003330000e8e8e8003def00000000000fff0fc00000000000000000000131d74741fef00000003ffcfc000003000a280c0d80000000c3c9b2a86f00000debfa3f73bfe00000000000000000000001ff1ff01b01b01b3f3f05050577333000000000000000077199fe49aafffffc00057ff1ffeff6cff7d5ff1ffe7e1fef03330493ffcfdecfdc0000000000036cdef5aebffb3fc6f0360adebfa3f003ff451b001f80057fbcf7460700000001b01b01b000005050500333000003030300021080199804900fff0fc02487e70000c06c0041413000000000003330493ffcfc00fdc00000c30002400d8050c3c98000000360adeb00000c7fe000036bf80487980f6006f1ff1ff01b01b01b3f3f05050577333b0004c4c4ca014a5071110e490aaaa3fe049154f1ffeff6cff7d5ff165858154a02220492aa8fd48a9e1c0030c860490c923528a9ba3304a0240a94b00007380000004940409153a8a6009000000001b01b01b000005050500333000003030300021080199804900fff0fc02487e70000c06c004141309a6260aa502220492aa8fca4a9c00000c30002400d8050c3c990cc250240a94b5315086ae618924b580487994a6624dfff1ff1ff1ff1ffff3f3f3f3ff77770000000000000000077770fff0aaaa3fc000154fffffffffffffffff65858754a7eeefffeaabff49abc0000000000018db33f28a9bef30da7edffb5f00000000000000000000153e9ae00000001ff1ff1ff1ff003f3f3f3f07777004f4f4f4f02d6b587fff8fff0ffff3fc36d9fef038fc7fc33cfcb700000000007eeefffeaabfc01abc500f3cf1436d8ffb3f3cfdb8000007edffb5f00007beae00006df586d9fb81ae00ddfff1ff1ff1ff1ffff3f3f3f3ff777700b0b0b0b005294a000000000000000004920000fffffffffffffff0000000000000000000000000000a030c3028490000000000000000000000000000000000000000000092000000000000001ff1ff1ff1ff003f3f3f3f07777004f4f4f4f02d6b587fff8fff0ffff3fc36d9fef038fc7fc33cfcb7f65858754a000000000000348000500f3cf1436d8ffb3f3cfdbef30da00000000ac2a000018612000006d9fbe8018400fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000003fffffffffffffffffffffff80000000000000000000000000000007fffff80000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000fffffffffffffffffffffffffffffffffffffc00003fffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000ffffffffffffffffffffffffffffff0000000000000000000000000000000000000000fffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff00000000ff0000f00000000ff00000f8000780070000f00fffc7f9e00003ffc003fc0f00007f800f800f007003c0ff1f380ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf7f81c719900000000000000920920920920fffa8a8a8a8ffeeeef3f3f3f3f0039ce703bbb836d833330550000000092493ffeaabffff679f80267037706d84cc1500000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff00000000ff0000f00000000ff00000f8000780070000f00c003806100003ffc003fc0f00007f800f800f007003c0c0e0c40ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e66ffffffffffffff000000000000fff00000000ff0000f00000000ff00000f8000780070000f00c000000000003ffc003fc0f00007f800f800f007003c0c000000ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf6000000007fffffffffffff920920920920fffa8a8a8a8ffeeeef000000000000000000000000000000003ffc7f9e92493ffeaabffff00000000000000000000003f1f380ffffff03ffc7ff8ff03fc78fff1f9fe7e3e7000000000000000007ffffffffe00000000000000000000000000000000003f3f3f3f0039ce703bbb836d833330553ffc7f9e00003ffc003fc0f00000000000000000000000000000ffffff03ffc7ff8ff03fc780000000000000000000000000000007fffff80000000000000000920920000000a8a8000eec0c0c0003fc63003c4403c903ccc03a8401c0182004924800aaa07e98001fd803c807903b00e84703080a28a00036c04900a803f070a801c140503860fc39cc32000000000000000001ffff0380380380000070c0c0c0003222013c3c3c3f00318c703bbb836d8333305536dc7f9e00003fe0003f00e00000000000000000000000000000f3cf00036c07fc0fc03f07003f0380e06061000000000000000006d87e70e320000000000000920920000000a8a8000ee00000000000000000000000000000000001f81e3004924800aaa07e000000000000000000000007e3cffa28a00ff6c3c907a8fff3f7a80fc741d1f9e000000001ffffffff80000000000000000000000000000000000000000000fcfcfc3f3ff7bc73fffbbffdbfff33fd76dfffff007fffe00fff07e001f9f8073807701b00cc147e3cfff3cf00ff6c3ffc7fcfff3f000000000000000fc39cc33ffffffffed87e70001ffff0000000000070070000000303000110000003f3f0000738003b801b0003301401f81e3000000000000000001f9f8073807701b00cc147e3cc00000000000000000000000003f0380e060610fc39cc33ffffffff8000000e33ffff1c01c00000380383030000c0c44022b0b0fc3c3ca53c63777bbffdbaaf33fd64db57ff007e3f000f3c06c001e1e0063007701b00cc146c3ce8c30000a24036c06f0a283633c06c27098d8a0a0310833451b495fc8050630c546970000000000070070000000303000110000003f3f0000738003b801b0003301401f81e30001c0e000c3012001e1e0063007701b00cc146c3cc3000fc00c0e081c10c0c309003c0300e060610f031cc33e79b7fff81c0610c33e6ff000000000000000000000000000000b0b0fcfcfca53def777ffffffaafffffe4db57ff1ffe3f00ff3c1ec1ffe7e1fef0fff1ff3ffcfdecfde8c30000a24036c06f0a283600000000000000fa3f73bff451b495fc805060001469700000003f03f03f00000f0f0f003330000ffffff003fff807ff81ff00fff0fc0ff87e70000000000000001ffe7e1fef0fff1ff3ffcfdecfdc0000000000000000000000033fc6f27e9edebff3f7ffffe79b7fff8000003cf7e6ffe000001c01c01c0c0003030308044400b0b0b0b005294a077770fff0aaaa3fc492154f1c703800cc30148165858154a0eee1ff2aa8fd48a9c000000000000000000000004c009058161214000000000000000000000004108000000000003f03f03f00000f0f0f003330000ffffff003fff807ff81ff00fff0fc0ff87e7038e0700330c0a4165858154a0eee1ff2aa8fd48a9cc03f000307010e023030c1223304a26c9e94bac2a7beaf86126df58e018228a784dd00000000000000000000000000000000b0b0b0b005294a077770fff0aaaa3fc492154ffc703803cc30348f65858754a7eeefffeaabff49abc000000000000000000000000000000000000000000000000000000000000000000000001ff1ff1ff1ff003f3f3f3f0777700ffffffff07ffff87fff8fff0ffff3fc7ff9fef000000000000000f65858754a7eeefffeaabff49abc000000000000000000000006f30da7edffb5fac2a7beaf86126df580000069af84dd0001ff1ff1ff1ff003f3f3f3f0777700ffffffff07ffff87fff8fff0ffff3fc7ff9feffc703803cc3034800000000000000000000000000030fc0000c38027004c0c3024000000000000000000000000000000070060400000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000920920920920000a8a8a8a800eeee0c0c0c0c000c63180444404920cccc0aa3ffc7f9e92490002aa803f098600059804880920b302a3f1f380ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e6680000000000000ff8ff8ff8ff8000fcfcfcfc00eeee0ffffffff00fffff07fff87ff8ffff0ff3ffc7f9e00003ffc003fc0f00007f800f800f007003c0c0e0c400000000000000000000000000000000000000000000000000000000000000000000920920920920000a8a8a8a800eeee0c0c0c0c000c63180444404920cccc0aa3ffc7f9e92490002aa803f098600059804880920b302a3f1f380000000000000000000000000000000000000000000000000000007fffffffffffffff8ff8ff8ff8000fcfcfcfc00eeee0ffffffff00fffff07fff87ff8ffff0ff3ffc7f9e00000000000000000000000000000000000000000000ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e66ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000003ffc003fc0f00007f800f800f007003c0c0e0c40ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e66fffffffffffffffc0fc0fc0000000f0f0f00000ccc00fcfcfc0000f7bc007ff807fc0fff00fc36c07e1c007fc0000fc0070007f8001f000f003803c030703080f3cf00036c07fc0fc03f070fc01c1f0783863fcfbdcf607e38e66ed87e771cdffff000000000fff000000000ff00000f0000000ff000001f0000780038000f003001c018200003fe0003f00e00007f800f800f007003c0c0e0c40ffffc003fe07fc0fc03f070fff1f9fe7e3e73fcfbdcf607e38e66ffc7e77ffffffffc0fc0fc0000000f0f0f00000ccc00fcfcfc0000f7bc007ff807fc0fff00fc36c07e1c0000000000000000000000000000000000000000003ff3cf00ff6c3ffc7fcfff3f7fc0fc7f1f9f9efffffffffffffffffed87e771cdffff0000000000000000000000000000000000000000000000000000000000000000000000007fffe00fff07e007fff81ff80ff03f03fc3c7e3cffffffc0fffe3ffc7fcfff3f7ffffffffffffffffffffffffffffffffc7e77fffffffe00e00000000000c0c000000088000b0b0000000a50000770007e00aa000f0240050181f800000f0001801f80001e000f001c03c00c180c128c30000a24036c06f0a28364c009058161214fa3f73bff451b495fc8050641094697000000fff0000000000ff000000f000000ff0000003e000078001c000f000c00e00604007e3f000f3c06c007e7e01ef00ff03f03fc3c6c3cfcfff000f3f037e06f0f3c367ffcff7fffffffff3f7ffffe79b7ffffe07867dffe6ffe00e00000000000c0c000000088000b0b0000000a50000770007e00aa000f02400501800000000000000000000000000000000000000000028c30000a24036c06f0a28364c009058161214fa3f73bff451b495fc805064109469700000000000000000000000000000000000000000000000000000000000000000000001ffe3f00ff3c1ec1ffe7e1fef0fff1ff3ffcfdecfdfcfff000f3f037e06f0f3c367ffcff7fffffffff3f7ffffe79b7ffffe07867dffe6ff000fff00000000000ff0000000f00000ff00000007c000078000e000f00030070018081c703800cc30148165858154a0eee1ff2aa8fd48a9f0fc0000c38027004c0c30246f30da7edffb5fac2a7beaf86126df5f0060469af84dd0000000000000000000000000000000000000000000000000000000000000000000000fc703803cc30348f65858754a7eeefffeaabff49abf0fc0000c38027004c0c30246f30da7edffb5fac2a7beaf86126df5f0060469af84dd920920920920000000000000000000c0c0c0c0000000004444000000000000000000009249000000000009860000000488000000000000003f000000000038000000000070000060000000c00040000000000000000000000000048448448400092000000000000000028282800c000000022204000000000000000000049002480000000045006000002408000000000000000a28a0000000490000000000a80001400000030002000000000000000000000000002122120004844840000000000000001212002828000000110220000000000000000000202412100000000201414000010440000000000000004920280000024200000000042800088000000a00100000000000000000000000000000000000000000c0c0000000880000000000000a50000000000000aa000002400500000000003000020000000060000000000c00002010000000000a2400000000a280000009000001200000000001450048004805004101408004900021221221200000000000000005001212120000000811100000000000000000000410884800000000209090000022200000000000000014049200000109000000000112000240000004800800000000000000000000000000000000000000003f00c0c0c070888000000000058294a00000000050aaa001892254000000000cc30148000000154a00000002aa80148a800000000498900000004928000004a000009400000000009240240031225028a09040000000000000000000000000000000000000000000000000000700000000c00000001000000000000000000000000000000000000000000000000000000000004c00002400000000000000002a002a000120014000004000004040000490490490490000000000000000005050505000000008888000000000000000000008241240000000008282800001110000000000000000051450000002480000000004500012000000140040000000000000000000000000000000000000000003f3f3f3f07777000000000002d6b58000000000555500036d8aa00000000033cfcb70000000ab58000000155400b654000000001436c00000014540000025800004a000000000028a0120006d8a8165028200000000000000000000000000000000000000000000000000000fff000003fc000000f000000000000000000000000000000000000000000000000000000000033f0001b80000000000000001580150000d800a00000380000302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff0003fc0003c00000000000000000000000000000001fe01f000003c0e000001e1800000000e0019000000000000000a8a8a8a800000000000000000c6318000000492000000000000000000000002aa8000000000059800000920000000000000000000fc000000700000000000e000180000003002000000000000000000000000000000000000000052525200a8000000000000000318c0c00000248400000000000000000000001502a000000000260c0000484000000000000000000036c00000a80000000001c00050000000c0100000000000000000000000002402402400000000000000000ccc001414140000000000000000000000000036c0000024800000000038022800000000000000000003800000514500000000000000000005400000000000000000000000000006d8000700000000000000000000000505005252000000000000000084063000001212000000000000000000000000514800000000006300002120000000000000000000091800005200000000003000240000003008000000000000000000000000c09c090002402400000000000330cca1a100141400000000000000000000f0091b0018c0120900000006cc00a0a000000000000003006c0228861014000000000000003648140000000014000000000001b01401230060c080610000000000000000000000000000000000000000000000008800000055000000000280000000000000000000000000000000000000000000000000000000001200005140000000000000000050000000a28000000002800000a00000000000000000000000505050000000000000000002108000000490000000000000000000000000414000000000010800004900000000000000000000024000005000000000008000a00000008040000000000000000000000001b6000c09c09c090000000000003334a00a1a1a1000000000000000000000fc02480071860702400000131450d0800000000000000fc1201d22808610000000000000009a221000000000b000000000000480a0004801820601080000000000000000000000000000000000000000000000700888000a055500000042a000000000000000000000000000000000000000000000000000000026048008614000000000000000a8400000f0c200001800428000108010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001110001554000054000000000000000000000000000000012004a00000041500000120a000000005000220001b61b61b61b6000000000000000004a4a4a4a000000000000000000000000000000030d86d800000000925250000000000000000000000500a28a0000000000000000108a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000777700000aaaa000000154000000000000000000000000000000000000000000000000000000018db00028a80000000000000005280000005140000000015000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007eee000eaa80001a80000000000000000000000000000007ec01b400000782a000006c1400000001a000c40000000000000000000000000eeee00000000000000000000000000cccc0aa000000000000000000003f000000000000000000b302a000000000000000000000000fc03800000000001c1800000030800000000000000000000006d86d86d86d800054545454000000000000000000000000000000000000000000000006db6c001554000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001110e00000000000000000000000003330c548000000000000000000000e000000000000000004c31480000000000000000000000003f07000000000003860000000c400000000000000000000009039039030006d8a1a1a10054000000000000000000000199801240000000000007e1c92001b62a0150000000000000130024000000001c3000000000000036c054000000000000b028000000000000000000000007e701cc00000000000000000000000000000000000303030000084200000000000000000009200000000000000000000000000000000000000000000000000c30c0009200000000000000000000000000000000000000000001240000000000000000000000000000000000000001100000000000000000000000000003301400000000000000000000010000000000000000000cc1400000000000000000000000000c08000000000006100000003200000000000000000000000240240009039030a0a00a1a100000000000000000000066019ec090000000000001e30048240c0a2840000000000006033c09000000003cc000000000003481ea100000000000507420000000000000000001f800018803200070000000000000000000000000000004c4c0003035280108000000000000000120480000000000000000000000000000000000000000000001430c00351204000000000000000000000000000000c400000036a02408000000006800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001818010800000000000012000000000000000000000000000003008000000000c080000186480000000000200190000000002402402400000a0a0a0000000000000000000000066601b600000000000000000010090008280000000000000ccc1b60000000000000000000000081210a00000000000248940000000000000000000000000000000000000000000000000000000000000000b0004c4c4ca014a500000000000000002049000000000000000000000000000000000000000000000021c0030c8604800000000000000000000000000000738000000494040900000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a6260aa50000000000000a40000000000000000000000000010cc2500000000531500000618900000000001400620000000000000000000000000000000000b0b0b0b005294a0000000000000000049200000000000000000000000000000000000000000000000a030c3028490000000000000000000000000000000000000000000092000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f65858754a000000000000348000000000000000000000000006f30da00000000ac2a000018612000000000068018400000000000000000000000000000000000000000000000000000000000000003ffc7f9e00000000000000000000000000000000000003f1f380000000000000000000000000000000000000000000001f81c7199000000000000000000000000000000000000000000003f3f3f3f0039ce703bbb836d8333305500000000000000000000000679f80267037706d84cc150000000000000000000000000000000000000000000000000000000000000000000000000000700700700700003030303001111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038061000000000000000000000000000000000000000e0c4000000000000000000000000000000000000000000000007e38e6680000000000000000000000000000000000000000000c0c0c0003fc63003c4403c903ccc03a84000000000000000000000098001fd803c807903b00e840000000000000000000000000000000000000000000fc39cc32000000000000000001ffff0380380380000070c0c0c0003222010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f0380e06061000000000000000000000000e32000000000000000000000000000000000000000000000000000000000000000000000000000000001c0000c010000000000000000000000000000000003f0001c003803000c0800000000000000000000000000000000381880000000000000000000000000000000000000000000c0c000018c000440024000cc0280000000000000000000000006060018c0088024033028000000000000000000000000000000000000000000f03c633cc00000000000000000000001c01c00000380383030000c0c44022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033c06c27098d8a0000000000000000000000030c4000000000000000000000000000000000000000000000000000000000000000000000000000001c0e000c301200000000000000000000000000003000fc00c0e081c10c0c309000000000000000000000000000000001c06100000000e000001c01c01c0c0003030308044400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c00905816121400000000000000000000000410800000000000000000000000000000000000000000000000000000000000000000000000000038e0700330c0a40000000000000000000000000000c03f000307010e023030c1200000000000000000000000000000000e018200000000000e00e00e00e0000c0c0c0c00888800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc703803cc3034800000000000000000000000000030fc0000c38027004c0c3024000000000000000000000000000000070060400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e6680000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffc003fc0f00007f800f800f007003c0c0e0c400000000000000000000000000000000000000000000000000000000000000000000000000000000fff00000000ff0000f00000000ff00000f8000780070000f00c003806100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f000000fc003800700fc0387000e060181c18c03042309f81c7199000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fc0000fc0070007f8001f000f003803c0307030800000000000000000000000000000000000000000000000000000000000000000000000000000fff000000000ff00000f0000000ff000001f0000780038000f003001c018200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f800000f0001801f80001e000f001c03c00c180c1000000000000000000000000000000000000000000000000000000000000000000000000000fff0000000000ff000000f000000ff0000003e000078001c000f000c00e006040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00000030000200e0000060007000e00c003020102000000000000000000000000000000000000000000000000000000000000000000000000fff00000000000ff0000000f00000ff00000007c000078000e000f00030070018080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff000000000000ff00000000f0000ff00000000f80000780007000f0000c038006010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2a954aa20004020100804020153a9d4ea86d00402010080402a4522914ad91e8040201008053e9f4fa85b0a06b8e802010080402011cb5936d54d3506c014aa552a964b80402010080402924924926d3198040201008051a8d46a3da48e688c0020100804020117b4112cf443385801008040201008ad9a846620d3e7e3f1f8fecb13804020100804f2793c9ed947a64890020100804020111b20eac73a31840010080402010087d8a70621bd1a01008040201009a0d8c335b08ca653299d82666006002010080402010bafcc2be302f428010080402010084d785c5d96cf20100804020100ae8b0b92bae00201008040201008396e545b0040201062d49eb4272cc120100804020100821644a58924ca0100804020100ac08caf22ab802010080402010080d5a425600402010080402010080400ab29804020100aa880010080554a90080402a754004020153a98020100a914a3d0080548a351004029f50a8074014fa793a9c00804729b4d0d802014ba6530534b80402014aa58020100a55280100805249319804029248a40020146a3d1c3000a35188b45004022f44a20580100a1d0c8500804568441804020141204a68000804027e3f89c02013f1f4f801009e4f67a12004f2783b9d80201119d4e82000804e67238804021f381bc0201009b8da0100804d86b0080402683514cd26800804ca673306002653218cc4010085cc2600a004025f2f174020109970b60100804b4590080402582b80402012b154020100838a80100804025029948a25000804184f270240201269309601008209449008040248238040201231140201009108601008040642008040201208040201008000201008040201200040201008fc0201008047c3d00804023c1d8e802011c8e06e36008d40201008046833008040232188c00201178b85a2c00804562a148045027008040226128900201118884220008043e1e0e80402010e06c021a0c86002010b8582a140080426120880402010803c0201008381a010602c14090080410070300402010281002010080c0401008040200,bitsTable⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem rows2 : tab2.checkRows = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem masks2 : tab2.checkMasks = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem sound2 : tab2.Sound := ⟨rows2,masks2⟩
def i2_0 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179]
def t2_0 : List (List Nat) := []
def q2_0 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok2_0 : Verified tab2 i2_0 t2_0 q2_0 := ⟨by decide +kernel,by decide +kernel⟩
def i2_1 : List Nat := [723,722,721,720,719,718,717,716,715,714,713,712,711,710,709,708,707,706,705,704,703,702,701,700,699,698,697,696,695,694,693,692,691,690,689,688,687,686,685,684,683,682,681,680,679,678,677,676,675,674,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,657,656,655,654,653,652,651,650,649,648,647,646,645,644,643,642,641,640,639,638,637,636,635,634,633,632,631,630,629,628,627,626,625,624,623,622,621,620,619,618,617,616,615,614,613,612,611,610,609,608,607,606,605,604,603,602,601,600,599,598,597,596,595,594,593,592,591,590,589,588,587,586,585,584,583,582,581,580,579,578,577,576,575,574,573,572,571,570,569,568,567,566,565,564,563,562,561,560,559,558,557,556,555,554,553,552,551,550,549,548,547,546,545,544]
def t2_1 : List (List Nat) := [[653,532,372],[653,532,424],[651,533,425],[645,528,371],[645,528,423],[621,560,536],[617,555,423],[617,555,532],[613,156,146],[613,218,169],[613,233,169],[613,233,218],[613,528,398],[613,550,399],[613,550,424],[613,550,528],[613,585,425],[610,576,423],[609,158,117],[609,158,149],[609,219,173],[609,344,329],[609,399,329],[609,399,364],[609,524,399],[609,545,398],[609,545,524],[609,577,399],[609,577,424],[605,540,520],[555,532,372],[555,532,424],[552,219,173],[552,405,104],[552,405,173],[552,405,219],[550,389,371],[550,528,371],[550,528,389],[550,528,423],[545,524,385]]
def q2_1 : List (List Nat) := [[613,233,218,169],[552,405,219,173],[550,528,389,371]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok2_1 : Verified tab2 i2_1 t2_1 q2_1 := ⟨by decide +kernel,by decide +kernel⟩
def i2_2 : List Nat := [543,542,541,540,539,538,537,536,535,534,533,532,531,530,529,528,527,526,525,524,523,522,521,520,519,518,517,516,515,514,513,512,511,510,509,508,507,506,505,504,503,502,501,500,499,498,497,496,495,494,493,492,491,490,489,488,487,486,485,484,483,482,481,480,479,478,477,476,475,474,473,472,471,470,469,468,467,466,465,464,463,462,461,460,459,458,457,456,455,454,453,452,451,450,449,448,447,446,445,444,443,442,441,440,439,438,437,436,435,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,401,400,399,398,397,396,395,394,393,392,391,390,389,388,387,386,385,384,383,382,381,380,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364]
def t2_2 : List (List Nat) := [[528,389,371],[515,356,119],[515,407,222],[495,390,236],[495,390,267],[494,233,103],[494,233,119],[494,344,329],[494,389,103],[494,389,119],[494,389,233],[494,399,329],[492,349,333],[481,159,119],[481,313,104],[481,390,236],[481,390,267],[479,108,103],[479,205,104],[463,215,168],[463,230,104],[463,230,168],[463,230,215],[463,386,363],[462,215,156],[462,218,169],[462,233,103],[462,233,169],[462,233,218],[462,385,344],[462,385,364],[454,218,159],[454,290,159],[454,290,175],[454,290,218],[453,158,149],[453,233,168],[453,289,149],[453,289,158],[452,189,117],[452,189,157],[451,156,146],[451,188,119],[451,188,146],[451,188,156],[451,344,329],[451,399,329],[447,236,221],[447,283,151],[447,290,159],[447,290,175],[446,204,149],[445,180,104],[445,180,108],[445,180,146],[445,180,169],[445,205,104],[445,205,146],[445,205,169],[405,219,173],[390,236,221],[389,233,103],[389,233,119],[389,233,218],[388,230,104],[388,230,215],[388,349,333],[385,344,329]]
def q2_2 : List (List Nat) := [[494,389,233,103],[494,389,233,119],[463,230,215,168],[462,233,218,169],[454,290,218,159],[453,289,158,149],[451,188,156,146]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok2_2 : Verified tab2 i2_2 t2_2 q2_2 := ⟨by decide +kernel,by decide +kernel⟩
def i2_3 : List Nat := [363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,346,345,344,343,342,341,340,339,338,337,336,335,334,333,332,331,330,329,328,327,326,325,324,323,322,321,320,319,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,285,284,283,282,281,280,279,278,277,276,275,274,273,272,271,270,269,268,267,266,265,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250,249,248,247,246,245,244,243,242,241,240,239,238,237,236,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,211,210,209,208,207,206,205,204,203,202,201,200,199,198,197,196,195,194,193,192,191,190,189,188,187,186,185,184]
def t2_3 : List (List Nat) := [[313,205,104],[290,159,119],[290,181,119],[290,218,159],[289,158,117],[289,158,149],[289,188,103],[281,132,104],[281,132,108],[281,205,104],[275,125,99],[233,218,169],[230,215,168],[205,159,119],[188,156,146]]
def q2_3 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok2_3 : Verified tab2 i2_3 t2_3 q2_3 := ⟨by decide +kernel,by decide +kernel⟩
def i2_4 : List Nat := [183,182,181,180]
def t2_4 : List (List Nat) := [[181,132,104],[180,108,103]]
def q2_4 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok2_4 : Verified tab2 i2_4 t2_4 q2_4 := ⟨by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def indices2 := ((i2_0 ++ i2_1) ++ (i2_2 ++ (i2_3 ++ i2_4)))
def cs2_3 := ((t2_0 ++ t2_1) ++ (t2_2 ++ (t2_3 ++ t2_4)))
def cs2_4 := ((q2_0 ++ q2_1) ++ (q2_2 ++ (q2_3 ++ q2_4)))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem good2 : Verified tab2 indices2 cs2_3 cs2_4 := (Verified.pair (Verified.pair ok2_0 ok2_1) (Verified.pair ok2_2 (Verified.pair ok2_3 ok2_4)))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ix2 : firstList tab2.n = indices2 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all2_3 : tab2.allCliques 3 = cs2_3 := good2.three ix2
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all2_4 : tab2.allCliques 4 = cs2_4 := good2.four all2_3
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
def perm2 : List Nat := [659,4243,1107,8275,5139,8723,1163,8331,9227,5251,8835,9283,666,4250,1114,8282,5146,8730,722,4306,1618,12370,5650,12818,1226,8394,1674,12426,9738,13322,5314,8898,5762,12930,9794,13378,1177,8345,9241,1233,8401,1681,12433,9745,13329,9409,9857,13441,5272,8856,9304,5328,8912,5776,12944,9808,13392,9416,9864,13448]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem enumeration2 : (List.range tab2.n).map tab2.get = enumerate perm5 perm2 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def tbl2 : Lists := ⟨cs2_3,cs2_4⟩
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
def tab5 : GraphTable := ⟨1899,0x234446888d10e22234444c88d10a32234435088d109c2234446508d10e14234442d08d10634234433108d105c4234444588d10a16234442988d10626234423188d10546234434608d10998234432a08d105a8234422e08d10538234446818d10e20634444c18d10a30634435018d109c0634446118d10e04634440d18d10234634431118d101c4634444198d10a06634440998d10226634421198d10146634434218d10988634430a18d101a8634420e18d10138634446428d10e10a34442c28d10630a34433028d105c0a344460a8d10e02a34440ca8d10232a344310a8d101c2a344421a8d10606a344405a8d10216a344111a8d100c6a34432228d10588a34430628d10198a34410e28d100b8a34444438d10a10e34442838d10620e34423038d10540e344440b8d10a02e344408b8d10222e344210b8d10142e34442138d10604e34440538d10214e34411138d100c4e34422238d10508e34420638d10118e34410a38d100a8e34434448d10991234432848d105a1234422c48d105312344340c8d109832344308c8d101a3234420cc8d10133234432148d10585234430548d10195234410d48d100b52344221c8d105072344205c8d101172344109c8d100a71c4438887110a321c4427087110e141c4418d071105c41c44285871106261c44151871109981c4416a071105381c4438817110a305c4427017110e045c4408d171101c45c44281971102265c44051971109885c4406a171101385c44384271106309c4417027110e029c4408ca71101c29c44181a71102169c44031a71105889c44066271100b89c4428437110620dc4415037110a02dc44088b7110142dc4418137110214dc4403137110508dc44046371100a8dc44264471105a11c4414c471109831c44068c71101331c44161471101951c4402d471105071c44045c71100a7226444c88990d422264270889910b42264331089905c42264429889908c6226415188990ca8226422e08990538226444c18990d406264270189910346264311189901c4626440998990846626405198990c28626420e18990138626442c28990cc0a26417028991032a264310a89901c2a264405a8990446a264031a8990c18a26410e289900b8a264428389908c0e26415038991022e264210b8990142e26440538990444e26403138990818e26410a389900a8e264328489908b1226414c48990c23226420cc8990133226430548990435226402d489908172264109c89900a7146428c851909c2146418d051905c4146418985190546146416a05190538146428c151909c0546408d151901c4546408995190146546406a15190138546418c251905c0946408ca51901c29464085a51900c69464066251900b8946418835190540d464088b5190142d464085351900c4d464046351900a8d464168451905311464068c51901331464065451900b51464045c51900a71a8435086a109c21a8433106a105c41a8423186a105461a8422e06a105381a8435016a109c05a8431116a101c45a8421196a101465a8420e16a101385a8433026a105c09a84310a6a101c29a84111a6a100c69a8410e26a100b89a8423036a10540da84210b6a10142da8411136a100c4da8410a36a100a8da8422c46a105311a8420cc6a101331a8410d46a100b51a84109c6a100a7138427084e105c4138415184e10538138427014e101c4538405194e10138538417024e101c29384031a4e100b8938415034e10142d38403134e100a8d38414c44e10133138402d44e100a7232846508ca0e14232844588ca0a16232842988ca0626232834608ca0998232832a08ca05a8232822e08ca0538232846118ca0e04632844198ca0a06632840998ca0226632834218ca0988632830a18ca01a8632820e18ca01386328460a8ca0e02a328421a8ca0606a328405a8ca0216a32832228ca0588a32830628ca0198a32810e28ca00b8a328440b8ca0a02e32842138ca0604e32840538ca0214e32822238ca0508e32820638ca0118e32810a38ca00a8e328340c8ca0983232832148ca0585232830548ca01952328221c8ca05072328205c8ca01172328109c8ca00a71c28385070a0a161c28189870a09981c2816a070a05381c28381170a0a065c28089970a09885c2806a170a01385c28380a70a06069c28085a70a05889c28066270a00b89c28280b70a0604dc28085370a0508dc28046370a00a8dc28260c70a05851c28065470a05071c28045c70a00a7216842d085a0cc42168429885a08c62168151885a0ca8216822e085a0538216840d185a0c446168409985a08466168051985a0c28616820e185a0138616840ca85a0c42a168405a85a0446a168031a85a0c18a16810e285a00b8a168408b85a0842e168405385a0444e168031385a0818e16810a385a00a8e168308c85a08332168305485a0435216802d485a08172168109c85a00a70c6818d031a05c40c68189831a05460c6816a031a05380c6808d131a01c44c68089931a01464c6806a131a01384c6808ca31a01c28c68085a31a00c68c68066231a00b88c68088b31a0142cc68085331a00c4cc68046331a00a8cc68068c31a01330c68065431a00b50c68045c31a00a71988331066208c61988151866208b8198814e06620c44598821196620146598820e166201385988310a66204469988031a6620438998802e26620842d988111366200c4d98810a366200a8d98820cc6620435198802d466204271988029c2e205c40b8815182e205380b8807112e201464b8804e12e201c28b88031a2e200b88b88050b2e200c4cb8802a32e201330b8802d42e200a7222c445888b10a6222c346088b0998222c32a088b05a8222c22e088b0538222c441988b1026622c342188b0988622c30a188b01a8622c20e188b0138622c421a88b1016a22c322288b0588a22c306288b0198a22c10e288b00b8a22c421388b1014e22c222388b0508e22c206388b0118e22c10a388b00a8e22c321488b0c15222c221c88b0507222c205c88b0117222c109c88b00a7142c285850b0626142c266050b05a8142c14e050b0a06542c089950b0988542c06a150b0138542c181a50b0216942c162250b0198942c02e250b0604d42c085350b0508d42c046350b00a8d42c161450b0195142c141c50b0117142c029c85310a6214c32a085308b8214c14e08531026614c30a18530838614c04e18531016a14c30628530438a14c02e28531014e14c20638530428e14c02a38530c15214c205c8530427214c029c31306260c4c16a031305380c4c089931301a84c4c04e131302168c4c066231300b88c4c08533130118cc4c02a331301950c4c045c31300a7118c23184630546118c22e04630538118c21194630146518c20e14630138518c111a46300c6918c10e246300b8918c111346300c4d18c10a346300a8d18c10d446300b5118c109c46300a70a8c15182a305380a8c05192a301384a8c031a2a300b88a8c03132a300a8ca8c02d42a300a71a30346068c09981a3032a068c05a81a3022e068c05381a30342168c09885a3030a168c01a85a3020e168c01385a30322268c05889a30306268c01989a3010e268c00b89a30222368c0508da30206368c0118da3010a368c00a8da30221c68c05071a30205c68c01171a30109c68c00a7133026604cc05a8133014e04cc0988533006a14cc0138533016224cc0198933002e24cc0508d33004634cc00a8d330141c4cc01171330029c6540ca8195022e06540538195030a16540838595004e16540c18995010e265400b8995020636540428d95002a365408171950109c65400a70b5016a02d405380b5006a12d401384b5006622d400b88b5004632d400a8cb50045c2d400a7117022e045c0538117020e145c0138517010e245c00b8917010a345c00a8d170109c45c00a70a7014e029c01384a7002e229c00a8ca70029c8d031a06340b8818d031306340a8c18d02d406340a7018d03190a340b8428d030b0a34098c28d02cc0a34097028d03182a340b80a8d03032a34088ca8d02c42a340870a8d03110e340a8438d030a0e34098838d028c0e34095038d03102e340a80b8d03022e340888b8d02842e340850b8d03084e34098138d03014e34088538d02444e34083138d02d112340a6448d02ca1234096848d028b1234094c48d02d032340a60c8d02c232340868c8d02833234084cc8d02c85234096148d02c15234086548d02435234082d48d028872340941c8d028172340845c8d024272340829c7102e205c40a8c171029c05c40b84271026309c4097027102e029c4088ca71021c29c40a8437102620dc4095037102a02dc40888b7102142dc4098137102214dc40831371029911c40968471025311c40a60c71021a31c4084cc71025851c40865471020b51c40941c71021171c40829c89831306260b50189829c06260c2c28982cc0a26097028983032a260b10a89821c2a260c28389828c0e26095038983022e260a10b8982142e260c0538982444e26083138982ca12260a2c489825312260b08c8982833226084cc8982c15226090d489820b52260a05c89824272260829c5182a305460a70151826309460970251822329460870a5182620d46095035182222d460850b5182214d460831351825a1146094c451821a3146084cc5182195146082d451821171460829c6a02d405a80a7016a02cc09a8097026a02c429a80870a6a028c0da8095036a02842da80850b6a02444da8083136a028b11a8094c46a028331a8084cc6a024351a8082d46a024271a80829c4e029c0538097024e021c2938095034e02142d38083134e02531138084cc4e020b51380829c8c231846308b8118c231066308a8198c22d086308a6218c23182a308b80a8c23086a308981a8c23016a308885a8c22c88a30896228c22c18a30886628c23102e308a80b8c23084e30898138c23014e30888538c22888e30894238c22818e30884638c22428e30882a38c22d032308a60c8c22c85230896148c22c15230886548c228872308941c8c228172308845c8c224272308829c7022e045c08a81970229885c08b80a70226069c08885a70225889c0886627022a02dc0898137022214dc0894237022118dc0882a370229831c08961470221951c08941c70221171c08829c81a30346068b11181a30266068a11981a2c286068a0e181a3032a068b10a81a3016a068911a81a20c6a068b06281a2438a06882e281a3022e068a10b81a3014e068911381a20c4e068a06381a2428e06882a381a2c232068a0cc81a2c15206890d481a20b52068a05c81a24272068829c11a22344468871111a22264468851911a21a8446884e111a22328468870a11a22168468831a11a2198846882e211a2222c468850b11a2214c468831311a2118c46882a311a21a3046884cc11a2195046882d411a21170468829c6222c445888a11962228385888b10a62224469888831a6222438988882e26222842d888911362220c4d88890a362220a8d888a0cc6222435188882d462224271888829c0e221c4438885190e221384388870a0e220c6838882e20e22142c38883130e220a8c38884cc0e220b50388829c8833106620cb4218832988620cc21a8833016a20cb2228832588a20cb0628832198a20cc2138833014e20ca2238832508e20ca0638832118e20c90a388320a8e20cb2148832c15220ca21c8832507220ca05c8832117220c909c88320a7140ca8195032988540c981a5032216940c96225032198940c98135032214d40c94235032118d40c82a35032585140c86545032507140c845c50320a7204cc0998132c28604ca0e18133016a04cb0628132438a04c82e28133014e04ca0638132428e04c82a38132c15204ca05c8132427204c829c1132226444c86a11132138444c885a1132198844c82e21132214c44c846311320a8c44c86541132117044c829c4232846508ca0e14232446908c831a4232438908c82e24232444d08c83134232428d08c82a34232435108c82d44232427108c829c0a32146428c84e10a320c6828c82e20a320c4c28c82a30a320b5028c829c6842d085a10a6216842c889a1096226842c189a1086626842888da1094236842818da1084636842428da1082a368428871a10941c68428171a10845c68424271a10829c4c42988531096224c42198931094234c42118d31082a34c425071310845c4c420a71850b0a161428385850b0626142438985082e26142818d85090a361420a8d850a05c61424271850829c0d421a8435084e10d42198835082e20d42118c35082a30d421170350829c41c2838507090e241c20b8907090a341c20a8d070909c41c20a7027084e109c20b8827082a309c20a7232146428c84e10a321460a8c84e02a32144438c84a10e32142838c84620e321440b8c84a02e321408b8c84222e32142138c84604e32140538c84214e32134448c84991232132848c845a1232122c48c845312321340c8c849832321308c8c841a3232120cc8c84133232132148c84585232130548c84195232110d48c840b52321221c8c845072321205c8c841172321109c8c840a71c2138427084e029c2128437084620dc21280b7084222dc2118137084214dc21264470845a11c2114c470849831c21068c70841331c21161470841951c2102d470845071c21045c70840a7216142c28584cc0a16140ca8584c42a161428385848c0e16115038585022e161210b8584142e16140538584444e16103138584ca1216122c485845312161308c8584833216104cc8584c15216110d485840b52161205c85844272161029c31846308c61170231842328c61070a3184620cc6115033184222cc61050b3184214cc61031331845a10c6114c431841a30c6104cc31841950c6102d431841170c61029c6604cc09981310a66048c0d98115036604842d981050b6604444d981031366048b1198114c46604833198104cc6604435198102d466044271981029c2e045c08b81070a2e04540cb81050b2e040c4cb8114c42e041330b8102d42e040a72305460a8c14e02a305440b8c14a02e30542138c14604e30540538c14214e305340c8c14983230532148c14585230530548c141952305221c8c145072305205c8c141172305109c8c140a71c05380a7014a02dc0518137014214dc05260c70145851c05065470145071c05045c70140a7206540ca8194c42a065408b8194842e06540538194444e06503138194c23206520cc8194c15206510d481940b52065205c81944272065029c11942328465070a1194222c465050b1194214c465031311941a3046504cc1194195046502d411941170465029c6214c429885210b6214444d88503136214833188510d462140b51885109c62140a70385070a0e14142c38503130e14133038502d40e140a7210d421a8435016a10d32228434c18a10d42138435014e10d22238434508e10d20638434118e10d10a384340a8e10d32148434c15210d221c8434507210d205c8434117210d109c84340a70c0d181a30342168c0d162230341988c0d18133034214cc0d14233034118cc0d02a330345850c0d065430345070c0d045c30340a7202d405a80b4c18a02d405380b4818e02d10a380b40a8e02d305480b4817202d109c80b40a7042d085a10b4198842d085310b4118c42d02a310b4195042d045c10b40a7088d111a22340c6888d10e222340b8888d111322340c4c88d10a322340a8c88d10d422340b5088d109c22340a7018d031a06340b8818d031306340a8c18d02d406340a7191132226444c18991122236444508d91120636444118d91110a364440a8d911221c64445071911205c64441171911109c64440a70b1116222c441988b1114232c44118cb1102a32c445070b11045c2c440a71831306260c4818d83110a360c40a8d831205c60c44271831029c0cc4198833104630cc40a8c331045c0cc40a7087110e221c40b8887110a321c40a8c871109c21c40a7017102e205c40a8c171029c8887110e221c2838887102e221c08b8887084e221c0538886d112221a6448886ca12221968488868b1222194c48886d032221a60c8886c232221868c8886833222184cc8886c85222196148886c15222186548886435222182d488868872221941c88868172221845c88864272221829c5086a10d42198835086a02d421888b5086604d421885350869911421968450865311421a60c50861a3142184cc50865851421865450860b51421941c50861171421829c85070a0e141c08b8507014e141b28485068b1214194c48506c232141a0cc85061332141b0548506435214182d485068172141909c85060a70c4198833106222cc41885331065a10c4194c431061a30c4184cc31061950c4182d431061170c41829c46068c0d18195034606842d181850b4606444d181831346068b1118194c44606833118184cc4606435118182d446064271181829c2a06540ca81850b2a060c4ca8194c42a061330a8182d42a060a72205c40b8817084e205c0538816d032205a60c8816c85220596148816c152205865488168872205941c88168172205845c88164272205829c5016a02d40598135016214d405a60c50165851405865450165071405845c50160a72045c08b8117014e045b08c81168332045b0548116435204582d481168172045909c81160a70445888b1116214c445868c11161330445865411160b50445845c11160a71085a10b4216444d08583134216833108590d442160b51085909c42160a70285850b0a160c4c28584cc0a160b50285829c8427084e109c0538426c852109b05484268872109941c84268172109845c84264272109829c3026604cc09885330265850c09865430265070c09845c30260a72029c05380a6c152029a05c80a64272029829c10a6214c429865410a61170429829c2226444c88983132226435088982d422264270889829c06260c4c18982d406260a71111a2234446508d111a0634446118d11190a344460a8d111a21c44465071111a05c44461171111909c44460a70a1194232846118ca1182a328465070a11845c28460a71031a06340c6428d03182a340c68171031909c40c60a70231846308c60a8c231845c08c60a7085190a321460a8c851909c21460a7015182a305460a71a22344468889911a22328468885a11a2222c468885311a22340c68889831a22308c68881a31a2220cc68881331a22321468885851a22305468881951a2210d468880b51a22221c68885071a22205c68881171a22109c68880a7132226444c885a1132214c44c889831322068c4c88133132216144c88195132202d44c885071322045c4c880a71942328465088b1194214c46508c23194220cc6508133194230546508435194202d465088171942109c65080a70b4216842d085310b42068c2d081330b4206542d080b50b42045c2d080a7116222c44588531116220cc4588133116210d445880b51162109c45880a70a6214c429881330a6202d429880a71a06340c68189831a06321468185851a06305468181951a06221c68185071a06205c68181171a06109c68180a71306260c4c18585130606544c185071306045c4c180a71846308c6118833184630546118435184602d461188171846109c61180a70346068c0d18133034606540d180b50346045c0d180a7106620cc4198435106602d441984271066029c0998133026602d409980a7190a32146428c15190a221c6428507190a205c6428117190a109c64280a70b0a16142c281950b0a141c2c281170b0a029c60a8c15182a205c60a8427182a029c0ca8195032a045c0ca80a7086a10d421a80b5086a109c21a80a7016a02d405a80a7110e221c4438507110e205c4438117110e109c44380a70a0e141c28381170a0e029c40b8817102e109c40b80a7022e045c08b80a7084e109c21380a7014e029c,0x2ebaffaebaffaebaffaebafffffffffffffffffffffffb6fb6fb6fb6fffffffffffffffffffffffffffffabfabfabfabfffffffffffebebebebffffffffffffffffffff9f9f9f9fffffffffddddffffffffffffffffffffffffffffffffff5d75d75d7fffffffffffffdb6dbfffffffffffffffd757d5fffffffffd75f5ffffffffffffffffd9e7ffffffeddffffffffffffffffffffffffaaaafffffffffffab6ffffffffffffffaafffffeafffffffff99ffffffebffffffffffffffffffc0ffffffffffc7ffffffffff8fffff9fffffff3fffbffffffffffffffffffffffffffffffffffffffffffffffffff1455d71455d71455d75d75ff5d75ff6ff6ff6ffffffff25b25b25b6df6dfffffffffff5f5f5ffffffffff15715715757f57f7df7fffc6c6c6d7d7ffffffff7bdfffffff1717173f3fffffff999bbfffffffffffd75d7ffffffedbfffffffe28a2aebaebaebfedbfffff925b6dbfffffeaffffff8a2aabfabfb7fff8a36bebffffffedffffff914fcfffffc9bbffffffffeafffffd7ffffff05555d75ff3ffff06db6fffffe7fffff1557f7fc5affffbfff03f3ffffc77ffffffcfffff7ffff80baebffffff86dfffffffff0affff17fffffe1fff3ffffffffffff5d75fffff6dffffff57ffd7ffff3ffbfffffff451401451401451401451400000000960960961b600012412412412400015151515000b8b8b9f801dddc1501501501500000c30c700505050500051451400c63380db6181818180018c630088880924199981542ebaff81ffe1b7c7f9fe7a8a28a28a000000125b600092490002aa8015fc03f0a2a0a800004ce00a28280028a28013380db098600059804880920b302a15fc0fc2f8fcf9d55540000007e001524000aa800fc03e154000e05400a807071980019805014198141f81f0e39e6fc000003f000e001c03f00e1c003818060706300c108c27e071c664baebffffedbfffffeafffaffffe7ff7ffffffc01451401451451575c51575c51575c36c36dbfdbfdbfc12412496c96c96cfcfffffffc54557d7d7ddfffc11411455c55c55cb2df7df09091b1b1bfffffffca57bdffffc14145c5c5d6bfffe22667fffd57fffff1455d75dbff92dbffd7ff8028a28ab8a2aeb86dbedfe092592d9ffff8abafbfe00aa2ae2ae1efbe00d8d8dffffff87bdfffe0517173fff0667ffe7ffff8abaeff1b7feffc045451575c5dbfc0964b7ffff8bafffc1455cdf0637ffe6ffc05c5ffff0cfffffff175ffcdfffe00a2aebaedfe096fffaebffc0abb7c1bff6ff82ffc7fff5d7fdbffc51575dbfc96ffd7fc55df1bfdfc5fe7ff5fbff5d51475d51475d51451450051450006906937b2582586d26d26d24904901d1d7d54540a8aafae2e3bff77547547545405401453cc31c9c9c94141d75d51414af633ffb7474746060295ec63332236d22afe67f428abaebb7ff25b7ffafffebaea8a28a28a000da592c36d249203eaa81575c7fbaeaaa02a003d863ae4a0a0ebaa280f633fdb7581807e31b223690fccfa1575dfe36ffdfffd555145000ba587c92483eaa8175cff755401b1d283aa0d9f7e0607e31c4727e6742ebff9bfffffa28a005d2c3c907a85d73f7a806c741d0d9ef03c633ccbaffb7ff8a2aebb7f92dffaff8abbe37fbf8bfcffebf7fc30000c30000c30000000000000000900900900000000d80d80d800000003030f00000a0a0a0000044c00c00c00c000000008208000303030000030c300008420004900e8e8e8000052bc00666006d8055f00fc28a280004b012402a05c3986180000000000124000006d8000007800150000c06180000000480006180000186000120004806e80000f0036006c01e01e15000302805030cf000000000c0000f0000078001800180c00008030006004020f0000f00300c0f00c3000c0810c27f451400ba587920f50bae7ef500d8e83a1b3de078c679975ff6fffa28a004b0920a85cea806282866c0c44c97effff5d75ff5d75d75451d75451d754500001b61a41a41a5f6df6db49b49b48007e747474002a2a2a2a0eeeff75f75d51d51d5001651457b7b72727201ff5d740294a51ffff5f5d1d1d005a94aeeccc1f6c0aaaa7f8028a28a1b6c1249fe2abffebaebaa3aea8a0061a0d2fb6d3690338e811454b7ffaaea8ea80528aff939393febae814a5ffffd74740aa57cccfb61557fc11452d849ff2bffdd5d754500a1a5fb4da4338e814556ff5d50257ce4fba12fffd1d0aa5799ecaabf828ab627eafffaea8a050d2fb48ce85156ffaa095f27d12ffe855ce578a2b64fae00a28a1b60927e2ae08a584fe5e0ab1eb8aceffc30c3fc30c30c00030c00030c0003c93c92402402403edbedb60360360000fcc0c0c3abaa8282801d113cc3cc30030030034d20820f6f6c0c0c003fc30c35a84203c93ebeba3a3a00b5295dd9983ed815554ffebaa28a03496d243a8557ff861860061800079241201f6d86c00661875450149fe01801801e1041fe060607f861878421e49fae8e8154af999f6c2aafff545052e49d457ff3030c0003a2403f61b0066187450293c300320f181e6190d3fa3a154af33d9557fe8a14b2695fff5d5140a1a5f6919d0a2adff5412be4fa25ffd0ab9caf1456c9f5faea8a034b690e855faa0ae4e8bfa15997159dfe00007e0000000000000000000000700700000000000700700000000000606000000060600000004400079879800000000069a00001edec00000007e00006b4000070058580000005280003b80007005500018186000004800d800605008fc0000000000000e00000038000000c0000c0000803f00000000380003f000000fc0000e00038038000018001c003803000c0c00020180302047e60618000744807ec3600cc30e8a05278600641e303cc321a7f4742a95e67b2aaffd142964d2be8c30000a24036c0230a28124c009058161214fa157395f4509494be180004806c0185026004181842742b32f4293ffffffffaebaffaebaffaebaffaeba000000000000000ffffb6fb6fb6fb60000000000000000000000000ffffbafbafbafba00000003ffdbdbdbd800000000000000000fffafafafa0000007f777000000000000000000000000000000001fffd7fd75ff5d7400000007fbedf6c0000000000007ff77dd7dd000007fededec00000000000007fbebe80003f7700000000000000000000000ffeeffaeba00000ffb7db00000000000fefba003f7b0000000ffafa0003ee000000000000000007fff5d7400007fb600000000ff7400fd800001fd00f00000000000000000000000000000000000000000000000001fffffffe1861fe1861fe1861fe1861fffe49e49e49e49ffff6df6df6df6c0000000001ffd5d5d5d400001fffe61e61e61e61fe9a69a7ffb7b7b7b00000001fd6b5a0001fff5f5f5f4000000feeee000000000007fd75d740003edb0000003fff0ff0c3fc30c3f9e4f24ff7dbed800003eeba800ffccf30f30fad34ffdbdbd8000003eb5a000ff7d7d00007eee000000003eeba007b600001ff99fe1861f5e49ff6fb600003eba801f9e61da7ef6000ed01ff5f40007dc0000007d7401d8000fffebae80000ff6c00000001fee801fb000003fa01e000000000001ff5d74001f6c00001f7407b0001f40e0000003fffffff00003f00003f00003f00003fff803803803803fff803803803803ff03030303ff03030303e2223fffcc3cc3cc3cc3fd34d34fff6f6f6f600000003fad6b40003fec2c2c2c3f4a529fdddc0003eaaa800ff0c30c3c927db6003aa07ff81f8007e00007e381c01f8e07007986079860691ff99e61e61f5a69ffb7b7b0000007d6b4001ecb0b0ea94fddc001d550079861a4f6c01a83ff33fc30c3ebc93fedf6c00007d75003f3cc3b4fdec001da03febe8000fb8000000fae803b0001d7f861875e49fed80075d4037986d3f600da07f403c000eba036003fc30c3c93ed803a83cc34f60343e81c00e8607fffff8000000000000000000000007ff8000000000007ff8000000000007f800000007f80000000780007ff8000000000007e000001fe00000001f8000007c000038007f800000007c00003c000380078000601f8000007000e001806010fff03f000fc0000fc703803f1c0e00f30c0f30c0d23ff33cc3cc3eb4d3ff6f6f6000000fad68003d96161d529fbb8003aaa00f30c349ed8035067807e000058700670380330c0b0c0a47e798769fbd8003b40558585529f70055501618527605430fc0000c38027004c0c30246f30da7ec01b40ac2a782a186126c147e00007007006060479869ec068585385184c40c30ff0c30ff0c30ff0c30ffffffff24f24f24f24ffff6df6df6df6dffff57575757fffffffffffffffff03f03f03f03ffff1c71c7fd7d7d7d7ffd75d75ffffffffffff3f3f3f3fff39ce7fbbbbfb6dfffffffffffffffffffffffffffffe186186187fffffe4924fffb6db7ffeaabfffffffff860781ffff918ffaebebffebaebfffffffffb3cfffd33fdbbfb6fffffffffffffffffffff0000ffffff00fff56dfffaabffffffff00fff0fd5ffabfffff33fff33fd7f5ffffffffffffffff81fffffe07ff8fff1fffffff1ffe3f3fcffffe7f9f7bfffffffffffffffffffffffffffffffffffffffffffffffff5d75ff5d75ff5d75ff5d75fffffffe000000000000001ffffffffffffffe000000000000000000000000157f57f57f57fffe00000007fffffffff800000000000000001fffffffffe000000fffff000000000000000000000000000000002baebaebaffffffc0000000fffffffc000000000000aeafabffff00000fffffffc0000000000000ffffff80007fff000000000000000000000015555fffffe00001ffffff0000000000155ffe007fff0000001ffffe0007fe00000000000000000fffffffc0000fffe00000001fffc01ff800003ff01f0000000000000000000000000000000000000000000000000000030c00030c00030c30c3fc30c3fc02402402493c93c06c06c06db7db7c1414155d5c3c3c3ffffcccffc00c00c00c0fc0fc10411c71b1b1b5f5f1451575def7ffedbfc0c0c0cfcfc2109ce666ee496ffffffff0c30fffc93fb6ff57ffff80000186186187f8009249e006db6f80aab81fff8fe000007e07e0038e28dafaf8a2aebb7ffedfe003f3f00e726ee4b7fffff81ffe3f5febfffc000030c3fc0093c1b6dbe0aab9fff9fc000fc0716be2aeff7c0fcfc0e71dc6fffff3ffcfdfbffe006187f8049e1b7c2bfffffc01f81c5f17fff87e1ce7ffffffffffc30c3fc93db7d5fffc0fc75f5ffcfceeffffff945575945575945575d75d7fd75d7fa582582586d80006dfedfedfffffffd4545454000606067e0011170155955955d5fd5fb0c31c01ffffffffff4514500318ce0125875f5f5ffffe318c03ffffe490666605501861fe012786df0ae7f9e28a2abaebaebaff496d80036dfffffaaa0003f001c0a2aaafeafd33803fffffffa28a004ce012c375ffff6601fffe482cc0a803f0070be173e70555575d7f9f8007fffffeaa003f00381555fb81fffea01c0c7ffffe601ffd0660507e01c38679bfaebafffc003ffff00fc0387abfe07ff81c18fff07e309f81c719906187f927b6fabfff81f8ebebff9f9ddffffff514500514500514500514500000000db0db0db0db00004984984986d80000000000000acacacfc0000000540540540540000e38e380161616160000000000e739c000002b2b2b3f000000003bbb8000000000002baebfc00001ffe0000000a28a28a28000001b6db000249b60000000157e000028a82a00006e70028b0b000000001b9c0000228fc000001bb800000000157e0003fc000005555000000ff00056d80000001fe000055000f01580000780033f000001700000003fc000f0000015d75fe00000fff00000000157e003fc000007f807800000000000aebaff000fff00000abf03fc000ff0780000000145140145145155d65155d65155d61a41a4dec96096036c36db7fb7fb7e7475f5515000001e181800644114114556556556514f30c7b7b7ffffff5d75450003d8c01a49495d7d7d6a57b18eefffdb4801f981d00006186012406d82a1f9c028a28aaca2abac36964b01b6df6fcfaaa000c301200aa2ab2ab0f618ffffffffaea8a03d8c0d21d75f59f8c7fffda43f30e800c3048db157ee04545155d62e961fb7dbffaaa00c3024145566c7fffea83615fd7d7f8c7ffc9f99d0186126cbff5ca2abad74b0fb7fea030c24caadb1fff4362bebf1fcf306192dafe0001860120360a1e600608d8af606133f865bf5d54535d54535d5451451401451403fdbfdbfdb6c36c064864b66d261260c0c3c00000a8aabeb2b113003553553551501503efbee38d2d2db5858c30c00035aff392401292bacacad4af001ddeefb60003c003028aaebad2c06dffa803026baeaa28a28a2807ff6db603649a4c1e000155d6301aeaaa80a81ffc71aedac2c6180007ff392003a2b2b3c00feefb0078018155d6c0fff40c13d555451403ff6c3d26931e00075d660355503f8d6b1801fc83cacafc00ddf03c030ebaf03fc308b945575ae961f6ffd4061849955b63ffe86c57d7e3f9e60c325b5fca2abad2c36fea0308aad8ffa18baf1f320cb78a28000a28000a280000000000000036036036000000012012012000000078787800002828280000666000aa0aa0aa0000003cf3c00024243600000000000294f0000000a0a0a00007bde00088c0000055780000a28a0006d8049800056001451400000000006d8000009200000fc00054000e005154000001bc00051b00000000006f0000008a0001f8004c00003f00005400380b00038002aaa8a2801fed8024d26000002bac000aaa03f02d60001f800159580003b8000000575803f00000514500ff6c024c000aeb000540fc0b001f800ac01c0015d607e0028a2806d824c005602a070b00701581c0158e000000000a28a00a28a00a28a00a28a0000db0d20d20d20001b61b61b61b6003f3a3a3a00000000000000000008a08a08a08a00b28a2803dbdbdbd80ffaeba0000000000004a4a4a4a02d4a5077770fb600000000000000000000000000000000500514014514030d0690186c36c19c7400000000011045045029457fedededff5d7400000000492928552bf777db00000000000000000000002200a28a050d231b0db19c740000000208a12bf7b7dd000054a4a552beef60000000000000000a014514286931b66740000021144afdbe8000a52af70000000000000000000000000000000000000000000000001febaebfebaebaeaa29aeaa29aeaa29fffffffedfedfec00036c324324324007e60606000545454540e889eebeebaa9aa9aa9ffff7df007b69696901fe18600d6b5a1e48009494949405a94a0eeee1f6c0000000005145141a486db1d40003fd75d75535d5453fffeff6030c8648330c0228a8a4ff55d54d54fffbeff4b4b4bfc30c3eb5af240925250aa57eeefb6000000228a297b6ea001fbabaeaa29fffec632192330c128a949ebaa9ff7ad2f30ed68a9494aa57ddec00002514a5db40014028a2850d2636cce800000422895fb7d00014a55ee000000000000145141a436c7400011457b740094aec000003f14517f14514514000514000514003b6fb6db01b01b03927924900900903ffffc3c3c35755414143ff333dd7dd4550550553ffde79e00f612121203f000001a52943802d6d4505053fff7bc1c44438002aaa8c0d7551453fdb0c92300aa47e28a28a00a280076db0d81c9241207fe786aa287d9f8aa2a82a9def3df8909097e000075295c01c51414ffdee445c01d55606aa29f6d2581aa3f7575d5453fffd8c6432466182515293d7553fef5a5e61dad15292954afbbd800004a294bb680146baa8a7ffec8649181454926aa7fad2b0daa294abdc0028a4b6a035d5453fd8648c0a93553ed2c351295d8029680028a28028a280000000000000000006d86d8000000000248248000000001f9f8000000a8a8000003b800022822800000000165800001212000001ffe000014a0003f0002828000002d6000044003f002a80078028a000036002401e028180051451401450000db61b0012482403fcf0154507b001545505503de7801212120000000a5280000a28287fbc0888000aaa0015451ec248015000880a28000a3600120903fcf01450f6028aa1bc084800094000a0a7fbc11005550028a7b120540014500051b001206f05143601546f02400940053f082a0a29b24140a2800360120782860aa3c240280a78850a644ffffffff5d75ff5d75ff5d75ff5d75fffffffffffffff0000000000000000000000000000000000000000ffff75f75f75f75fffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000001fffaffaebfebaebfffffff800000000000000000007feefbafbafffff8000000000000000000000000000000000000000000000000000000000ffddff5d75fffff00000000000000000fdf75ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffff8a28bf8a28bf8a28bf8a28bfffdb7db7db7db7fffc93c93c93c93ffffffffffffababababffffffffeebeebeebeebfffffff8000000000000000000000000001ff6b6b6b6bffffff00000000000000007faebaebfffc0000000003ffc5fc517f14517f7dbedbfcf27927fffffdd757ffffddf75f75fffff000000000000000000000f6dadaffff8000000000003dd75ff80000001ffbbfebaebffffe00000000000000001fbeebff800000000000000000000000000000000000000ebfd75d7ffff000000000001bdd7fe0000000000000000000000001febaebffe00000001eebf80000000000000003fffffc014514014514014514014517ffc36c36c36c36fffc124124124127fcfcfcfcfffc54545457ddddfffc114114114117f2cb2cbff09090909ffffffffe5294bfffffc14141417eb5ad7e2223ffffd5557fffc514517b6df249fff55ffff8bf8a2fe28a2fefb7db7f9e4f24ffffffbaeafffffbbeebeebffffe000000000000000000001edb5b5ffff0000000000007baebff000000033c47f14516d7b6f393c93ffffdaeaffff7dd7ff00000000002ad6d7fff000000000b5d7fc0000187e28a2ebdb73927ffebabff7baffc000000056bfc0000d75fc0003f14517b6f927ff57fdd7f000002d7e000d7800000000028a28028a28028a28028a280006d86d86d86d800024824824824801f9f9f9f800a8a8a8a83bbb80002282282282280596596001212121207fffff80a52947ff8002828282816b5ac044447ff82aaa9fe00a28a286db04927f8aaf0001401450051450186c36c02090490cf3f045152dc004411411414b2c0090909ffffff05297ffc020a0a2ad60447ffc555ff04514b6127fcaf80088028a28286d8024124cf3f05155b808228960427ffc4bf80282aad608ffaaafe0a2ad89fabc00051451436c024b3f1455b804525813fe4bf015587d5e28ad93eb8028a286d8249f8ab8229613f9782ac7ae2b3b00003f00003f00003f00003fffffff007007007007fff007007007007fff03030303ff03030303ff1111f03f03f03f03ffff1c71c7fc1c1c1c1ffc30c30ff18c63f924f3f3f3f3fff39ce7fbbbbfb6df3333f55fffffffffffffffffffffe000000001fffffe00007ff80001ffe001fe001fe07860781ffff918ff860e0ffe1861fe463f927b3cfffd33fdbbfb6fa67eafffffffffffffff0000ffffff00fff0007ff801fe01fe0f00fff0fc07f81f87c733fff33fd7f5f33f5fffffffffff81fffffe07ff8fff1fe07f8f1ffe3f3fcfc7ce7f9f7b9efffffffffffffffffffffffffffffffffffffffffffffff45147f45147f45147f45147fffffffb6fb6fb6fb6ffff24f24f24f24ffff57575757fe00000000000000157f57f57f57fffffffffffd3d3d3d3ffd75d75fe0000000001ffffffffffffffffffffffffe000000000000000000000000000028a28a28a3ffffff6db6fff92493ffeaabfc0000000aeafabfffffffffae9e9ffebaebfc0000000fffffffffffffffff000000000000000000015555fffffffffff524fffaabfc00000155fffffd4ffabf0001ffffffffffffe000000000000000ffffffffffffffffffc00001ffffffffff8003ffffff0000000000000000000000000000000000000000000000003cf3cffcf3cffcf3cffcf3cffffffff6df6df6df6dfffc0000000000000000000000000000000000000003ffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000079e79e79e7fffffedb6dffe00000000000000000001ffffffffffffffe0000000000000000000000000000000000000000000000000000000003ffffffffffffffc00000000000000003fffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051400051400051451451fd1451f81b01b01b6dbedb812012012493c9385050555d58606067e001117015415415455fd5fbcf3dffe4848494f4e5145575b18ce012587474747ffffbdefff333ff6dfe666055000007e000380070060182000028a28a28a3f006db6dc012492702aab03f001c0a2aaafeafdbfffca24a7a728aaeb4ce012c375ffffffffb3ff6fecc0a803f00700e03061055551451f9fedb849249c2aab3f00381555fbfe529caadc0c7ffffffffffffe60507e01c38618bfa28a3fff6dfc93fabfc0387abffff4fd7c18fffffff09f81c719900001f8038038181881f8e0e18c9f9dd9bffffc30f3cc30f3cc30f3cf3cf3ff3cf3f936936936db7db74984984986d80005454545400acacacfc00eeee0ffcffcffcfffffffbefbffd61616160014514500e739c06db02828283f00318c70222382498000000028a28fc0db7124e2ac0001861879e79e79e7f24db6dba49b6000aaa0157e01f87ffffffffffffffa8b0b000a28a01b9c06d8228fc01338123824c00000157e07e29c56000fffff3cf3fffdb756d8002aa01fe01f0fffffffd5802a0783833f003381705800003fc0f8f1c000145147e06db892715600000157e3f29cac0007f9f7b80000000000a28a3fdb7927ab000abffe9eb00fffff000000186180186180186180186180000000490490490490000db0db0db0db0000a8a8a8a801f9f9f9f801dddc007807807807e00030c30e000000000000000000000000000007878787e006318e0000000000000000079e79f81b6e0000000000030c30c30c00000092490006db6c00155403ffc03f00c0f03f000231c0000000000000000000000679f8026700000000000003ffc0fc000000000001e79e7e01b6e0000000000000000001ffe1f80000000000000000000000000000000000000003cf3cfc0db70000000000003ffc7e0000000000000000000000001e79e7fb6e00000001ffff800000000000000000000000000000028a00028a00028a00000000d80d80d8000000090090090000028282800003c303000c88000000aa0aa0aa0001e79e000024242400028a28007b1803480003a3a3a000f7bc0199806d803f303a0000000000000000000000000000140005140000c06c0002012001050018602401545505501ef3c012121200514507b181a43ae8e83fde199836c7e61d00000000000000000280028a00c0d80080480105018604828aa0de08481146c2bfa3a3fdef33dbf33a0000000000018005140606c409085061849954379244a6c57d1fb9de6000000000000000000000000000000000000000000000001861801861861879e61879e61879e09209249b49b49b0c90c96cda4c24c1a9afaaa2a151557d6563bff77987987fe7fe7fe69a7df7da5a5b6b0b1aebaa8a6b5fe73ffb0000741414001e318031100c900780060001451401b60248150604030c30c3cc30f3c1249a4d86c934983d5542abac7fbffffff3ff3ffefb5db5858d75514ffe73fd8745050798c3110648f00302a8a1ec490a9827e67e1879e75c9b7a4d263d554ebacff7fffe7fdad63553f9f79414798da26978061d147b64d6103000a280c0d881210a0c30932a86f24894d8afa3f73bcc0000000000051401b012050611543c48531747b36400003cf0c33cf0c33cf0c30c30c00c30c06c96c96c9248248fdbfdbfdb6d86d8f5f5f55454fffffffcfcfffee3303303fc03c03c5147861848486c00005145000529e0036c0b0b0fc3c3ca53c63111801240aaf00fc30c3cf3c936c930150ac3879e786186186180db249247fdb6db1faaa9ffff9ff1e7f81e01e378c30a36000028a000de003607fcf0f3f3189801207e01e1ff9e7d9602870c0ccfc30f3c2b936049a4c02aa857587e3fffc7f85ac0aa3f1e028280318441200000a283648a0057861e795c9b04980a95d67efff9fe16053f3c1406210028a369280c30f3c93649854aceffcf9614e628322028d200001860001860001860000000000000120120120000000360360360000000a0a0a00001e1e1e00006660000600600600000008208000d8d8d80000a28a000f7bc006d800606060000108400333002481ffe01f8061860004901b602a1f87000000c30c30c30000492480036db60055500fff07e000003c03c00186000000000000000000000001e1e006300000000000000f3c1b000000000000186180004900db6d805550fff0fc000780300000000000078780630000000001e786c000000030c30002480db0153ffcfc00f00c000000003c0c000079e6c0000186180490db0a9f9c0783000000786000798000000000c30c00c30c00c30c00c30c00004904904904900006d864864864800fcd4d4d400a8a8a8a81dddc003cc3cc3cc3cc00d34d3400f6d2d2d203fd75d41ad6b43ffc000000000000000000000000000000000000000000000000000000006006180186180104824806190c90669a8451516fff99e61e61f5a69fe969697faebafd6b5ffe0000000000000000000000000000000000000c3300c30c128490c64324669aa5152dff3cc3b4f5a5eebdafc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e79e7fe79e79e78619e78619e7861f6df6db64b64b64fffffffedfedfedfffffafafafffffffffffffff80079819819819801a28a2801ec24242407e28a2834a52876d80585858580294a5038888724855551fe0618618092419246a954ffcf3cf3c33cf0c3edb65b27fffbfdbffdf5fffffffff330cc0cc3a9453f121212fc5145ea52bb6fd96161d529c88b927aaafff30c349a4b575798660186182509218c8648cd354a2a5bfe798769eb4bdd7b5f80000000000000000000000000000a030c30284910c923528a9bef30da5a56bb5f000000000000000000186180920c91a953f9869a5aeb8000000000000f3cf00f3cf0000c30000c30000c30db0db0090090091ff1ff01b01b01b3f3f0505053f3f0f0f0f773330cf0cf0030030032cb04107fffc6c6c6fffc5145ffdef7fedb4f4f0303035ac210ff999fe49fffffffcf3c30c36c93fb6fd5fffe01e79e78679e1861b6cb648fff7fb67fbea7fffeff80661981980528a0024242400a28a14a506d8b2c2c0aa5011102495547e6618290490aaa703303cf0c3146c9ffdfedffbebffffff0c330250109022928bab0b0aa502209aaafec30a4245aba879e186a364efdbdebfffff46609404815297585410d5f0c24496b3cf0c36c9fdbf5fff3305048553b0a11af089a00000000000000018600018600018600000001201201200000003603603600000a0a0a00001e1e1e00666000000006006006000082080000d8d8d8000a28a003def01b6000006060600042100333009201ffe1f80006186012406d82a1f9c00000000c00030c00010090000c06c0041400c3c13000000300300041006c6c6c0145143def0db000181801083330493ffcfc00c3048db157ee00000001860001200301b004140c3c260000600831b04537960060601086613ffff8186126cbff0000030c0009003601430f26000c020d82b7ac030231ff86192dafe0001860120360a1e600608d8af606133f865bffffffff3cf3ff3cf3ff3cf3ff3cf3ffffb6fb6fb6fb6ffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff9ff9e7fe79e7fefb7db7fffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffff8079e78079e78079e78079e7fff86d86d86d86dfff8ff8ff8ff8ffff9f9f9f9fff9f9f9f9ffbbbbfff867867867867fe596597fffffffffffffffffffffffffffffa7a7a7a7fd6b5affffffffffffffffff9e79e7f6dbfffffffffffff3ff3cffcf3cffdf6fb6ffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000006799fe79e7daf6dfffffffffffffffff800000000000000000000000000000000000000000000035fcf3cfd7b6ffffffffffff80000000000000000000000000000007e79e7f6dffffffff80000000000000000000000000000f3cf00f3cf00f3cf00f3cf0000db0db0db0db0001ff1ff1ff1ff003f3f3f3f003f3f3f3f077770000cf0cf0cf0cf00b2cb2c03fffffffc0ffffff07ffff8fff004f4f4f4f02d6b587fff8fff0ffff3fc03cf3cf0db63ffcff3fde00078079e01e79e030d86d81c7e3fe19e7e19e7e5b801986786782965fffffffffffffffffffff84d3d3c55affffffffffffe19e796ffffffff003300f3cf050db31f8ff99e7e9e7eb7030cf12fffffffffff54f4f55afffffffffd3cf5bfffff8a01e79e286db1ff67e79fb7219e4bfffffffea7abffffcf3dbffff00f3cf0db1ff3f3f70cf2ffffff4f5fffcf7ff451401451401451401451401ffffffb61b61b61b61fff241241241241fff51515151fff9f9f9f9ffddddf501501501501fffc71c71fd05050507fd145147fce739fdb6f81818181ff8c631f8888f924f9999f5580000000000000000000028a28a28a3ffffff6db6fff92493ffeaabfffffffffa2a0a80fffdce3fa28283fe8a28ff739fdb798607fd98fc88f927b33eac000000000000015555fffffffffff524fffaabffffffff55fffffd4ffabfffff981ff98fd1f4f99f580000000000ffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000003cf3c03cf3c03cf3c03cf3c03ffffff6c36c36c36c3ffffe3fe3fe3fe3ffff3f3f3f3fff3f3f3f3ffbbbbff03f03f03f03fff8e38e3ff8f8f8f8fff3cf3cff9ce73fb6dc0000000000000000000000000000000000000000000000000000079e79e79e7fffffedb6dfffffffffffffffffffffffe7e1f81fffb9c7fe7c7c7ff9e79fee73fb6e0000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffe07fffe07fffe07fffe07fffffffc7fc7fc7fc7ffffc7fc7fc7fc7fffe7e7e7e7ffe7e7e7e7ff777780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a28a00a28a00000000000db0db0000000000920920000000a8a8000000fcfc000ee000000000a80a80000038e000000282800000a280001ce0036000000c0c000018c000440024000cc0280000fc0007000e00c030400005145145140000db6d8002492400555007ff83f00005405400071c0001414000145001ce01b00303000c6004401201981407e00e01c060c20aaaa28a003fdb0092490055507ff87e2aa807e0a501543f1e0c0c00c6088240cc28fc03870c317f451401fed87920f51ffe7ef501f8e83a3f3de078c679bf038e33200000000000000000000000000000000000001860001860001860001e79e01e79e01201201201b61b61b01b01b01ff1ff1e1e1e1f9f9414141f9f9999dd801801801f81f81041071c6060607c7c61861e7908439c926c5050507e006318e044470493066660aa51451f81b6e249c559fe7b0c30f3cf3cf3c0249b6db0db7fffe3ffff2afff3fec300fc0fc090e38c303e3e30c3cf2439c936451f80267024704984cc152afc0fc538acf9dffffe79e01ffb61fffff8ffff3fff3fdfff81fc7ff8ffcfe7c67e006702e0b0660a7f81f1e39e6028a28000db012402a00fc1c2a007050140e18c0308431000000001451401b6124151f9d501c5051cd81889900003ffc003ffc003ffc003ffff03ffff03f03f03f03fe3fe3f03f03f03fe3fe3c3c3c3f3f3c3c3c3f3f3333b80f00f00f00fc00061861c007070707000c30c3006318c04920f0f0f0fc00c631c0eeee0db60cccc154f3cf3f036dc7ff8ff3fcf7ffffffffffffe07ffffff1ffffffc7fffe7fffe7fc181e07e000463801838380061860118c0490cf3f004ce06ee0db09982a7ff81f8ff1f9f380003cf3c00036c0001ff0007e007e03803f003801f00781c180000000000000000000000000000079e78001b603fe07e01f8387e00e0f83c1c3000000000000000003cf3c036c3fe3f3f3bf038f8f398000000000000001f80001f80001f80001f800000003803803803800003803803803800018181818001818181800888801f81f81f81f8000e38e3800e0e0e0e0018618600c631809241f9f9f9f801ce7381dddc1b6c199982a9fffffe07ff8fff1fe7f9e000000000ffffc000003fe00000ff8000fc000fc03800000000000000000000000000000000000000000000000000000000000000000000000000007fffe0007fc0003fe000fc00fc07000000000000000000000000000000000000000000000000ffffc003fe07fc0fc03f0700000000000000000000000000000007fffe07fc7fc7e7e7000000000000000000000000000000000c30000c30000c30000000000900900900000000d80d80d800000f0f0f00000a0a0a000ccc000000c00c00c000008208000030303000030c3000210801240000e82828003c6300622019200f330d40028a28036c04902a0fce06186180186000024904800db61b007f9e055140f60180600600084100181818006186021080920e8a0a0f3186220c91e666a55143d892153f7fcc0c30000e8900fd86c07f9e1d141ecf0c00c83c607986434f2828f31b44d2f33d7a28f6c9aff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f80001f80001ffe001ffe001ffe001c01c01f81f81f81c01c01f81f81f818181e1e1e18181e1e1e1119986606607f8078078a28f0c31b1b1f83839e79e186a53c636d936161f878794a78c6eef77ffb755e67fae1879e7926db6fffff5ffffffffff03ffc003fff8fc0fffe3f03ff3c3ff3c3ec3cff03c03c6f1863cfc1c1cf3c30dbc636c9ff9e1e7e637f77fdbfccfd7ff3cfb7ffffffe1981860000512001b0d800f3c0a280d8618009018c033048280505006308824066294506c9147ba30c00028900db01bc28a0d930024160584850280c420cd146d257f860001201b01e14198010606108506446d1a5c003ffc003ffc003ffc0000fc0000fc0fc0fc0fc01c01c0fc0fc0fc01c01c3c3c3c0c0c3c3c3c0c0cccc44ffcffcffc0fc0fdf7df1c73f3f3f07073cf3c30def78c6db27fffffcfcfffff9cfffeefff6fffccff5fffffffffffffffffffff80001ffe07ff800003f1f8000fc7e001e7801e780d800000780780030c0000383800061800c6012003c3c00c600ee0360198281e783607e1e3cc3fc3ffc000f3f003f1f801e781e781b0000f006000e00603040f0f00c61dc6c0cc53cf0d9fbcf7e7ff80079f81bf037879e1b001e018070303087818e619f3cdbffffffc003f03f03c3c300f06070c64f0cecdf37f80000000000000000000001f80001f800000000003803800000000003803800000018180000001818000880000000001f81f8000038e0000000e0e0000061800018c0048000001f9f800039c001dc00d8001980a00007ff803f007e0781e300000000000003f0000001c0000007000030000300400000fc0fc0071c00007070000c30018c024007e7e01ce01dc06c0330503ffc7e0fc3c79800000001f80003800001c00030003008001f80e001c00c06081f9f81ce3b8d8198a7ff9fbf79ec000003f0001c003803000c0803f0380e060610fc39cc33ffffffff80001f8038038181881f8e0e18c9f9dd9bffff000000fc0000fc0000fc0000fc0000000e00e00e00e00000e00e00e00e0000c0c0c0c000c0c0c0c008888000f303303303300345145003d8d8d8d80fcf3cf0694a50edb00b0b0b0b005294a077770fff0aaaa3fc0c30c30124836d8ff2a9fffe07e001f80001f8e07007e381c01e6181e6181a47e661981987528a7e6c6c6df9e79fd4a576dfb2c2c3aa53f777fff555ffe618693db7feaf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffe07fffe001ffe001ffe001ffe3fe3fe07e07e07e3fe3fe07e07e07e7e7e1e1e1e7e7e1e1e1eee667fffffe7fe7fe7ffffefbefffff9f9f9ffff9e79fffbdeffdb7fffffffffffffffffffffffffffffffffffffffffffffffffffffc0fc0fc003f0000071c0e001c703800cc300cc3014800cc3303300a51400d8d8d803cf3c294a0db165858154a0eee1ff2aa8fccc30521b63f54f9e01f8000161c019c0e00cc302c30290186604a06360cf25175616154a7ddff555fd86149dbf57c3f000030e009c013030c0908cc1289b27a52eb0a9efabe1849b7d7f80001c01c0181810660a1b1ea7614ef5e1374000000000000003ffc003ffc003ffc0000000fc0fc0fc0000000fc0fc0fc00003c3c3c00003c3c3c00ccc000000ffcffcffc001f7df00003f3f3f0003cf3c007bde036c0003fffffc00fffe01ffe07fc03ffc3f000ffffc0ff81ff0fc3f380000001f8007ff8000e07e000381f801878018782601fe7fe7fe1efbe01f9f9f8079e787bde1b63fffff3fff1ffe3fe7ff9f9fffeff3fe7efdc003c003ffc0c0fc00e07e0187818784c3cffcdf0e7e19e6f2ffffffffffffffffffffffffffffe18007ff8607e40fc87861e4d9ffb7d3f4f6f5fffffffffffffffffc003ffc0fc0fc3c3ccffdf3f3defffffffffffffffff81ffff81ffff81ffff81fffffff8ff8ff8ff8fffff8ff8ff8ff8ffff9f9f9f9fff9f9f9f9ffbbbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffff03ffff03ffff03ffff0001ff1ff1ff1ff0001ff1ff1ff1ff003f3f3f3f003f3f3f3f07777000ffffffffffff03fffffc03fffffffc0ffffff07ffff8fff00ffffffff07ffff87fff8fff0ffff3fc0ffffff1ffe3ffcff3fde001f81ffe07fffe071f8ff81c7e3fe19e7e19e7e5bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff30ff03ffff4f1ff31f8ff99e7e9e7eb7ffffffffffffffffffffffffffffffffffffffffffffff9e07fffe78ffb1ff67e79fb7fffffffffffffffffffffffffffffff03ffff1ff1ff3f3f7fffffffffffffffffffff451401451401451401451400000001b61b61b61b600012412412412400015151515001f9f9f9f801dddc1501501501500001c71c700505050500051451401ce7380db6181818180018c630088880924199981547fffff81ffe3ffc7f9fe7a8a28a28a00000036db600092490002aa803ffc03f0a2a0a80000dce00a28280028a28037380db098600059804880920b302a3ffc0fc7f8fcf9d5554000001fe001524000aa803fc03e154001e05400a80f071980019805014198147f81f1e39e6fc000003f000e001c03f00e1c003818060706300c108c27e071c66400000000000000000000000000000000000003cf3c03cf3c03cf3c03cf3c000000036c36c36c36c0003fe3fe3fe3fe0003f3f3f3f003f3f3f3f003bbb83f03f03f03f000038e38e00f8f8f8f800f3cf3c039ce701b6c3fffffffc03ffffc1fffe1ffe3fffc3fcffffff03ffc7ff8ff3fcf79e79e79e0000006db6c001ffff8007ff807ff807e1e7e1f80001b9c01e7c7c0079e7806e701b61ffff00ffe0ffe1ff1ff87e7ff81f8ff1f9f3bfffc000003fc003ffe001ff807f807c3fc003c0fe01f81e0e3ffc03fe0fc3e3fc3cff03e3c73cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffe07fffe07fffe07fffe00000007fc7fc7fc7fc0007fc7fc7fc7fc0007e7e7e7e007e7e7e7e00777707fffffffffff8007fffff81fffffffe01fffffe07ffff83ffc7fffffff807ffff83fffc3ffc7fff87f9fffffe07ff8fff1fe7f9efffffffff000000ffffc003ffff000fff00fff00fc3ffffffc003fff03fffff00ffffc0fff83fe3fffe01ffc1ffc3fe3ff0fcfff03f1fe3f3e7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000ffffffffffff000ffffffffffff000ffffffff00ffffffff00ffff0ffffffffffff000ffffff03fffffffc03fffffc0fffff07ff8ffffffff00fffff07fff87ff8ffff0ff3fffffc0fff1ffe3fcff3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001860001860001860000000000000001201201200000001b01b01b00000001e1e1e0000141414000019980180180180000000104100006060600000618600010840009201d1d1d00001ef7800ccc00db01ffe01f851450001b602480541f8730c30000000000024800000db000003f0002a000380c30000000090000c30000030c00024000900dd00007e006c00d80fc03c2a000e0500a0e19e00000000180001e00000f000300030180001006000c008041e0001e0060181e01860018102184028a28000db012402a00fc1c2a007050140e18c030843101f8e399b451401b6124151f9d501c5051cd8188997ffffffc003ffc003ffc000000000000003f03f03f00000003f03f03f00000003c3c3c00003c3c3c0000333003ff3ff3ff0000003efbe000ffffff0000ffffc003fff801ff03f3f3f00003def001ffe01ff03ffc03f0f3cf00036c07fc0fc3f0e7fffe00000000007fc00001ff000007e0007e000701fffe000001fe001fff80007ff8007f801f81ff0000fc00fe01f81f80787e001c0f81e1c300003cf3c00036c0001ff0007e007e03803f003801f00781c18003fc01f03c1c03c300fc1c38c32079e78001b603fe07e01f8387e00e0f83c1c31fe7dee7b03f1c7337cf3c036c3fe3f3f3bf038f8f39bffffffffffffffffffffffffffff8000000000007ffffffff8000007ffffffff8000007fffff80007fffff80007ff807ffffffff8000007fffe001fffffe0001ffff8007fff003fe07fffff80007fff003ffc03fe07ff807e1ffff8007fc0ff81f87e1c000000000ffffc000003fe00000ff8000fc000fc0380000003ffc000fc00000ff00003f0007c01c0001fe003e003c01c00f03000fc0e01c0c1880007fffe0007fc0003fe000fc00fc07007ff87e03fc0fc3e38007f803e07838078601f838718640ffffc003fe07fc0fc03f070fff1f9fe7e3e73fcfbdcf607e38e66ffffe07fc7fc7e7e77ffffffffffffffffffff000000000000000000000000ffffff000000000000fff000000000000fff00000000ff00000000ff0000f000000000000fff000000fc00000003fc000003f00000f800700000000ff00000f8000780070000f00c000003f000e001c0300c2000000001fffffe00007ff80001ffe001fe001fe0780000007ff8001f800001fe00007e000f80380003fc007c007803801e06001f81c03818310000ffffff00fff0007ff801fe01fe0f00fff0fc07f81f87c7000ff007c0f0700f0c03f070e30c81fffffe07ff8fff1fe07f8f1ffe3f3fcfc7ce7f9f7b9ec0fc71ccdfffffffffffffffffffffffffffffffffffffff80001f80000000000000000000001c01c00000000001c01c000000000018180000001818000000110001e61e60000000001a6800007b7b0000007ff80001ad0000fc0161600000014a0000ee000fc0154001e06180000120036007814063f000000000000038000000e0000003000030000200fc00000000e0000fc000003f000038000e00e0000060007000e00c00303000080600c08101981860000512001b0d800f3c0a280d8618009018c033048281d1d01ef1986c1fe794506c9147ba30c00028900db01bc28a0d930024160584853e8fdceffd146d257f860001201b01e14198010606109d1ecdfd1a5ffffffffffffc000000000000000003fffffc000000003fffffc000000003fffc000003fffc000003fc003fffffc000000003ffc0000ffff000000fff00003ff0001f803fffc000003ff0001fe001f803fc003c0fff00003f007e00f03c0c00001ffe07ff800003f1f8000fc7e001e7801e780d80001ff9ff801f7c0007fff8007ff807fe07e00fcfc03de01fe07e07f8781e783607e1e3cc3fc3ffc000f3f003f1f801e781e781b0ffff1fe3ffe7feff7c3f3f03de3fcfc3fcf3cf0d9fbcf7e7ff80079f81bf037879e1b3ffe7fbfffffffff9fbfffff3cdbffffffc003f03f03c3c33ff3efffffff3dffff37f8000000000000000007fffffffffff8000000007fffff8000000007fffff8000007fff8000007fff8007f8000000007fffff80001ffe000001fffe00007ff8000ffc01f8000007fff8000ffc003fc01f8007f81e00007ff803f007e0781e300003ffffffffff007ffffc01fffff03fff03fff1fc0003fffffc03ffc000ffff000fff00ffc0fc01fffe07fe03fc0fc0ff0f03ffc7e0fc3c7987ffffffff9ffff87ffffc3fff3fff3f9ffffbfe7ffcffdfef87fff87fe7f9f87f9e7ff9fbf79efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000fff000000000000fff000000000000ff00000000ff00000000f0000fff000000000000fc000003fc00000003f000000f800007000ff00000000f80000780007000f0000c03f000000e001c00300c02007e07e001f8000038e07000e381c006618066180a401e67987980d69a01ededec07fffe35ad0ff8b2c2c0aa507770ff95547e6618290db1faa7cf00fc0000b0e00ce070066181618148fcf30ed3f7b7fff6bfab0b0aa53eeffaaafec30a4edfabe1f8000187004e0098186048de61b4fdbff6bf5854f7d5f0c24dbebfc0000e00e00c0c08f30d3dbfd7b0a77af09ba000000000001fffffffffffffffffe000001ffffffffe000001ffffffffe0001fffffe0001fffffe01ffe000001ffffffffe001ffff80007fffff8007fffe007fff03fe0001fffffe007fff00fff03fe01ffe1f8007fffe07fc0ff87e1f9c0fffffffffffffc7ffffff1ffffffcffffcffffdff03ffffffff1ffff03fffffc0ffffc7fff1ff1fffff9fff8fff1ff3ffcfcffff7f9ff3f7efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000003fffffffffffffffffffffffc003fffffffffffc003fffffffffffc03fffffffc03fffffffc3fffc003fffffffffffc0ffffff00ffffffff03fffffc1ffffe3ffc03fffffffc1ffffe1fffe3ffc3fffcff03fffffc7ff8fff3fcff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000006d86d86d86d800000000000000000054545454007e7e7e7e007777000000000000000071c71c0000000000014514500739ce036d800000000006318c000000249066660551fffffe07ff8fff1fe7f9e000000000000000db6d80000000000aaa00fff00fc00000000003738000000000a28a00dce036c000000166000002482cc0a8fff03f1fe3f3e700000000007f8000000002aa00ff00f8000007800002a03c1c000006600005066051fe07c78e7980000000fc000000700fc0380000e000181c18003002309f81c71997fffffffffffffffffffffffffffffffffffff492028492028492028000000a28a004b04b04b0db0000484484484000920a8a8a8a8005c5c5cfc00eeee0428428428000a806186380111111002828a28a006319c06db028282800c0c63180222044920cccc0aa175d7fc0fff0dbe3fcff3c92490000145140092db0002480124155400afe01f82485000540267002488014145140099c06d82280302cc01204490598150afe07e17c7e7ce5000a28a003f000500490554007e01f040a807010505403838300c0cc0108a0cc0a0fc0f871cf301451401f8000920e01f80701501c028303830606044613f038e3325d75fffff6dffffff57ffd7ffff3ffbffffffe000000000000000000000000000000decdecdedb61b60000000000000001f5f5f55150bebebff9f9fffdc000000000000000f3cf71c000000000075d75450f7bf9cffec0000000001ef7b1800000db49fff99fd2ebafffffffdb7fffffffc000000000000001b7b6db000000003faaa15fff3fe00000000006fe3800000003aea8a1bf9cff60000007f8c0000da4ff33e95fffffaffffffe00000000007fb60000000faaa0fff3fc00000fc0000ea87e7c00001f8c001c9f99d1ffffefffff00000003fdb00001ea3ffcfc0003f000747e7800f00cf37fffffffebaebffffedbfffffeafffaffffe7ff7fffffff0c00030c00030c0000000000000000000000000000003603603600000003c3c3c000000000000003330030030030000000000000000c0c0c00000c30c00000000012403a3a3a00003def00199801b603ffc03f0000000036c00000a83f0e61860000000000000000001b6000007e00000000701860000000000001860000061800000001201ba0000fc00d801b01f807800001c000141c33c00000000000003c00001e00000006030000000c0018000083c0003c00c0303c03000030004309fd145007fb61e483d47ff9fbd407e3a0e8fcf781e319e6ffffffffc0000036c0002a3f38003800a398030132ffff8a02490a024900000024901424901406906937b2582581091090002422421d1d7d54540a8aafae2e3bff70890890002142141453cc302424008889d75d51414af633ffb0909001414295ec60881136d22afe67f428abaebb7ff25b7ffafff1400124804920280da592c080904843eaa81575c7f850010a10a03d8605004444ebaa280f633fd88050507e304113690fccfa1575dfe36ffdff82202490140ba580241213eaa8175cff082141b02113aa0d9f014147e3022727e6742ebff9bfffc04920285d2c02427a85d73f04286c089d0d9e0a3c133ccbaffb7ff8a2aebb7f92dffaff8abbe37fbf8bfcffebf7fc30000c30000c30000000000000000624624000900900d80d80d800000003030f000004a4a00a0a044c00c00c00c000000005140208303030000030c300005281084900e8e8e8000052bc00666006d8055f00fc12480a284b009092a05c39861800000000000c0904806d8000007800085140c061800000003041061800001860000c1084806e80000f0036006c01e01e08514301125030cf00000000028900f0000078000514180c00004830006002420f0000f00300c0f00c0a28c0490c27f451400ba587920f50bae7ef500d8e83a1b3de078c679975ff6fff4920284b0484a85ce428611286628c24c97efe0000000000000000000000000000001b61b6decdecdec0000000000000007e7ff5f5f42a2abebebeefffe000000000000000596f3cf00000000007fff5d7452bdeffffe0000000000b5fbde00000ff6cabfffff8a2aebaedffc96dffebffc00000000000000036de6f600000000ffbe855d7dff00000000000f79e00000003febae83deffff0000001fef0000fb63ffffc55d77f8dbff7fe00000000002edec000000ffbe85d7ffe000006f0000fba37fe00001fef001edffff8baffe6ffff0000000176f60001fe975ffe0001bc007d37fc00fc0effaebfedffe28abaedfe4b7febfe2aef8dfefe2ff3ffafdfffc30c3fc30c30c00030c00030c0000000000000000003edbedb603603600fcffc3c3c00000000001df333cc3cc30030030000000000f6f6c0c0c0fffc30c0000001fc93ebeba3a3a16bf7bddd999fed957fffff00000001bdb0000fa97ffff861860061800000000001f6d86c01fe78000003d9fe0180180000001fe060607f861800001e49fae8e83fdef999f6c7ffff80000f6001d4ffff3030c000000003f61b01fe7800007b3c300000f181e6000d3fa3a3fdef33dbffff0003d806bffff5d5142ededf693fd2ebffff5437be4fa6fffd1fb9dff5d7fdbffc000001bd8003e97fc001e00e9fc03c1bf5fbffe00007e0000000000000000000000700700000000000700700000000000000000000060600000000000079879800000000069a00001edec000001ffe00006b40003f0058580000000000003b8003f000000078186000000000d801e00018fc0000000000000e0000003800000000000c0000003f00000000380003f000000fc0000e00038038000000001c003800000c0c00000180300047e60618000744807ec3603fcf0e8a0f678600641e303cc321a7f4747fbde67b7ffffd147b64d7fe8c30000000036c06f0000364c000058160014fa3f73bfe001b015fe180000006c0780066000181802747b37e06170051450000001404921404921404920000db0d20d20d2049000212212212003f3a3a3a00151515150777704500011211211200b28a2824004848480ffaeba014a528fff050012121202d4a5081110fb6055553fc01451450db60924ff155e00a00a024280924030d0690208442419c7408a2a5b80220890890294500242425ff5d740a52fff810484855281117db0aabfe08a296c24ff95f0104140492050d202110919c740a2ab7041121281097dd097f01212552822f6555fc1455b13f57802809242869021267428ab702244a04be897e092a172bc515b27d70051450db0493f1570452c27f2f0558f5c5677fe1861fe18618600018600018600001b6000c48c48c49f6df6db01b01b00007e6060602a009494940e889e61e61801801800580a28a7b7b60606001fe186050294a1e49f5f5d1d1d005a94aeeccc1f6c0aaaa7f8a0249241a488491d42abffc30c30030c000030c4624fb6c3600330c044928a4ff00c00c000a514ff030303fc30c0294af24fd74740aa57cccfb61557fc449229092ea2bff98186000024c49fb0d80330c0492949e18004a78c0f302569fd1d0aa5799ecaabf8924a44b4afffaea8a050d2fb48ce85156ffaa095f27d12ffe855ce578a2b64fae2809241a4424742ae224509745e24a2cb8aceff00003f00000000000000000000003803800000000003803800000000000fc030303030300000001c2223cc3cc00000000034d00000f6f600000003f000035a00003802c2c000000160a529dc000380142aa8c0c30000018926c003012a47e000000000000070000001c0000001986060000291f800000001c0001f8000007e000070001c01c000002a94e001c005556060000a4c0180aa3f3030c0003a2403f61b0066187450293c300320f181e6190d3fa3a154af33d9557fe8a14b2695f461800024c49b60118249492600252c0b04aa7d0ab9caf492492a5f0c0001893600c12930014c0c153a15997492980000000000000000000000000000000006d86d86d86d800000000000000001f9f9f9f800a8a8a8a83bbb80000000000000000596596000000000007fffff80a52947ff8000000000016b5ac000007ff82aaa9fe00a28a286db04927f8aaf0000000000000000186c36c00000000cf3f045152dc000000000014b2c0000000ffffff05297ffc0000002ad60003ffc555ff04514b6127fcaf80000000000286d8000000cf3f05155b800000960003ffc4bf800002ad6007faaafe0a2ad89fabc00000001436c00033f1455b800025801fe4bf001583d5e28ad93eb8028a286d8249f8ab8229613f9782ac7ae2b3bffffffff0c30ff0c30ff0c30ff0c30000000000000000ffffb6fb6fb6fb6003f3f3f3f000000000007777ffff30f30f30f3000000003ffdbdbdbd80ffffff0000000ffffffafafafa02d6b5ff7770fff055553fc00000000db60000ff155ffff87f861fe186000000007fbedf6c19e7e000005bffe6798798000007fedededfffffe00007ffffbebe855aff777ff8aabfe000016c007f95fffccff0c3000000ffb7db19e7e0000b7fcf30003f7b7ff803fffafa55afeeff555fc0005b01f57ffff5d74286dffb667e28ab7ff744bfdbfc97ffd2bf7abc515b27d70000000db0003f1570002c03f2f005875c5677fffffff80001f80001f80001f80001fffc01c01c01c01fffc01c01c01c000000000001ff8181818000001fffe61e61e61e61fe9a69a7ffb7b7b7b01fffffffd6b5a1fffff61616160000000feeee1ffe000007fff8618600003edb1fe003fffc0fc003f00003f1c0e00fc70380000003cc30000ffccf30f30fad34ffdbdbdbffffffeb5affff6585800007eeefff0003ffcc30007b6ff01fff99fe1861f5e49ff6fb633cffeba96ff9e61da7ef6fffed7fff5f4ab5fddfeaabffd74b7dbeafebfc30c00000ff6ccfc0006fbcc001fb7f807ffa57ef578003607affe1860001f6c7e00fe6007b7e0ff4beeb80c6ffffffc000000000000000000000003ffc000000000003ffc000000000003fc00000003fc00000003c0003ffc000000000003f000000ff0000000000000003e000000003fc00000003e00001e00000003c000000fc00000380070000030007ff81f8007e00007e381c01f8e07007986079860691ff99e61e61f5a69ffb7b7b7ffffffd6b5fffecb0b0ea94fdddfffd557ff9861a4f6dffabf3c03f00002c3803381c0000005860003f3cc3b4fdedfffdafeac2c0000fbbfc003fb0c003b7c0f87e000061c013800006180037986d3f6ffdafd6003de07c30036f0ff0000380380003003cc34f6ff5ec01dc3c06cffffffff86187f86187f86187f861800006d86d86d86dffffdb7db7db7db0000000000000a8a8a8a800007fff9879879879800596597ffedededec000000000a52940007ffd7d7d7d0000003fbbb80000000000000a28a280000492000000fffc3fc30ff0c300186c36ffdf6fb60000004515003ff33cc3cc014b2fff6f6f600000005294003fdf5f40001fbb800000000045140012400007fe67f86180286dffdbed800000515007e798097fbd80004a07fd7d0001f700000000a280090003fffaeba00003fdb000000007fba007ec00000fe8078000000000000028a280002480000022801200002804000000fffffffc0000fc0000fc0000fc0000fffe00e00e00e00fffe00e00e00e00003f3f3f3fffc0c0c0c007777ffff30f30f30f30ff4d34d3ffdbdbdbd80000000feb5ad0000ffb0b0b0b002d6b5ff777000005555003fc30c300db7f6d8001541ffe07e001f80001f8e07007e381c0019e7fe61805bffe67987987d69a7fededec000001f5ad0007b2c2c055aff770000aaa01e61816fdb00150ffccff0c30faf24ffb7db00001f5d400fcf30ed3f7b0007680ffafa0003ee0000003eba00ec00075fe1860286dffb600028a80de604bfd800941fd00f000051402400ff0c300dbfb600150f302fd8028fa070005041fffffe000000000000000000000001ffe000000000001ffe000000000001fe00000001fe00000001e0001ffe000000000001f8000007f8000000001fffffff000001ffffe00000001f00000f00001fffe00007ffe000001c0038001ff803fffc0fc003f00003f1c0e00fc703803cc303cc30348ffccf30f30fad34ffdbdbd8000003eb5a000f65858754a7eee000eaa803cc30d27b600d419e01f8000161c019c0e0033cfec3016ff9e61da7ef6000ed0156160ab5fdc00aaa05860b7d80a8c3f000030e009c00cff0c06fbcc369fb006d02b057e05461837b029f80001c01c007f80fe61a7b01a160be0a60f0bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000003fffffffffc00003ffffffffffffffffffffffffffffffff00000003fffffe0003fffffffffc000001ffffe00000000000fffffffc0007fff0000007fffffffffffffffffffffffffffff800007ffff801ffffffffffffffffffffff8000007fffe001ffffff0000fffe000000007fffe00ffe00003ffffffffffffffffffffe00007fff803ffffffffffe001ff03ffffc000ffc000000fffc03f8001fffffff80001fffc00000003fff803ff000007fe03e000000000003fffffc003ffc00003ffc0ff0003fc1e0000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000007fffffc0007ffffffffffffffffffffc0007ffff801ffffffffffffffe007fe0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000ffffc003fffffffffffffc003fff00fffffffffc03f87ffffffffffffffffffffc0000ffff007ffffffffffc003fe07ffff8001ff8000001fff807f0003fffffffffffffff800fffc07fffffffe01fe0ffc07c001ffe07e007fffffffffff807f87fffffe07c7f83c01f8e0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000001ffff8007fffffffffffff8007ffe01fffffffff807f0fffffffffffffffffffffffffffffffffffffffffff8007fc0fffffffffff00fff03ffffffe0fc7fffffffffffffffffffffffffffffffc03fc1fffff87e3fffffc3cfffffffffffffffffffffffc0f8ffff8f3ffcdfffffffffffffffffffffffffffffe000000000000001ffffffffffffffe0000000000000000000000001ffffffffffffffe00000007fffffffff800000000000000001fffffffffe000000fffff000000000000000000000000000000003ffffffffffffffc0000000fffffffc000000000000ffffffffff00000fffffffc0000000000000ffffff80007fff00000000000000000000001fffffffffe00001ffffff00000000001ffffe007fff0000001ffffe0007fe00000000000000000fffffffc0000fffe00000001fffc01ff800003ff01f0000000000000000000000000000000000000000000000000030c3fc30c3fc30c3fc30c3ffffffff6c36c36c36c0001b7db7db7db7fffea2a2a2a0000000000000000000fc0fc0fc0fffff8e38e005f5f5f5fffa28a28000000000000fcfcfcffff18c600eeeff24800000000000000000000000000000061861861ffffffedb6c000db6dfffd550000000000181e07ffffb9c00bafafffd1450000000000cf3fffb3006eff240000000000000000000000003fffffffc0015b7fff5500000000003fffc057ff5000000cffff3005fe8000000000000000007ffffffe0003fff800000007fff00ffc00001ff81f000000000000000000000000000000000000000000000000006187f86187f86187f86187fffffff80000000000000036fb6fb6fb6ffff80000000007e7e7e7e007777001f81f81f81ffff80000000bebebebffe0000000739ce036d81f9f9f9fff8000001dddfc00066660551fffffe07ff8fff1fe7f9e0c30c30c3ffffff00000001b6dbfff00000fff00fc0303c0ffffc0000175f5fff000000dce036c19e7ffe0000ddfc002cc0a8fff03f1fe3f3e700007fffff800002b6fffc0000ff00f8007ff800affc003c1c19fff8000bf8066051fe07c78e7980ffffff000007ff800fc0380fff001fe01c183fc03c309f81c71997fffffffffffffffffffffffffffffffffffff000000000000000000000000000000db0db0db0db00006d86d86d86d80000000000000fcfcfcfc0000000000000000000000e38e380161616160000000000e739c000003f3f3f3f000000003bbb8000000000003fffffc00001ffe0000000000000000000001b6db00036db600000001ffe000000000000006e70028b0b000000001b9c000033cfc000001bb8000000001ffe0003fc000000000000000ff00056d80000001fe000000000f01580000780033f000001700000003fc000f000001fffffe00000fff000000001ffe003fc000007f807800000000000ffffff000fff00000fff03fc000ff0780000000001860001860001861861fe1861fe48c48c48c001b60036036036dbedbea4a4a40150181819f800445c000600600607e07e30c301c0d8d8dafafa4924050c6338049600606067e7e631818333774909999815406187f8049e1b7c2b9fe7800000c30c30c3fc9200db00036db7d502a00fc0070000003f03f23038146d7d7d2480a133804b0001f9fa60c1377484b302a00fc01c2f85cf9c00001861fe01b600db6df502a0fc00e00007e1c0b5f428703007e7e60c0ee8998141f8070e19e60030c3fc0db00dbe2a3f00e000fc702f9470603f3074c27e071c6641861fe49edbeafffe07e3afaffe7e777fffffe1840521840521840500000014514012c12c12c36c0001261261261b600000000000000303033f003330020520520500015018618e005858585800000000018c67012400acacacfc00000000eeee0000000000000c30ff036c036f8a80000430c2000028a28024b6c000926d8000000001f807010c0a000a8099c00a2c2c00000000267012008a3f0000006ee00000000001f81c05f1400028001451400fc0015b600000001f8060201501c05600000e080cfc000005c00000003f0301c40000575d7f800003ffc0000000055f800ff000001fe01e00000000000030c3ff6c1b7ea00000ff85fa000ff0f00000000006180006180006186187f86187f80000000000000000d80d80db6fb6f8000000000078787fe7e199f700180180181f81f80000000363636bebe00000003defe71b7b0181819f9f8000000ccddc0007ffe67f41861fff927f6dfeafffff0000030c30c30ff0000000000db6df0000003ffc1f800000fc0fc0000051b5f5f0000006fe71bd8007e7e00004ddc003fccfa03ffc7ebfd7fff800006187f80000036db7c00003ffc3f0001f8002d7c001f8f01f9f80003b807e6747ff9fbf7ffc00c30ff0000036f800fff3f003f000be01f9e0fc01c3cdffffffff86187f927b6fabfff81f8ebebff9f9ddffffff0000000000000000000000000000006f66f66f6db0db0d9bd9bd9b6d86d8f0f0f000000f0f0ffcfc0000000000000000000079e7b8e36f6f6d61630c300007bdfce0000ebebeb3f3ff7bc007ffbbed80fff00fc030c3fff0000dbfc00fc38000000000000000dbdb6d86d9b6db1f800007ff800000000000037f1c6bb6b0b1860000dfce0006e8fcfff003fbbec07e01e007ff8017f8070c00000000003fdb0f6db6c780007ff800000007e35ac6003f00f3f3ff00377c0f00c0fff007e0c27f5d75fffed87ffff51ffe7ef57ff8fffa3f3dfff8fe79bffffffff0c30ff0006df00fce03f017c0e63f038cbfffe28a00028a00028a000000000000000d80d80d80000000000000000000001e1e1e000000000000001998002a82a82a8000000f3cf0000d8d8d800000000000f7bc0000000000000001ef7800333000001ffe000000000001b601b60001f800514500000000001b60000000000003f0000000038014550000006f000146c0000000001bc000000000007e001300000fc00000000e02c000e000aaaa28a007fb600db6d800000fff0002aa80fc0b580007e0007e7e0000ee0000001ffe00fc00000000003fdb00db0003ffc000003f02c007e003f0070007ff81f800000001b60db001f80001c2c01c07e07007e38000000000000000030c00030c00030c02402400091891800000006c06c06c141401494800003c303000c8800000000c00c00c104018600001b1b1b14501248007b18034800000c0c0c21018c00666484803f303a0000c30c02480db0543f38000000018000618009048c000180d80a290018602400000060060030c00d8d8d8a024907b181a400030300c606664247e61d00186091b62afdc000000030c009180060360a2901860480000c0606362246c2800c0c0c60cc4bf33a030c24d97fe00000618048c006c290618480018181b126c50061865e60c325b5fc00030c02406c143cc00c11b15ec0c267f0cb794043094043080000043080a43080a06906937b2582580c90c96cda4c24c181878000000000786061986611091080040a40a1453cc31a5a5b6b0b18618000000f631b122525759595a95e003bbddf6c0007800600001861923601b6a506042800218408610140da592c06c934983c0000030c1b0a0020520503d8635db5858c300000f6318907456567801fddf600f00300030c6c36d2982044043080a0ba587a4d263c000030c361040a1b1ad63000d8a79595f801bbe0780600619b1b5611728aaeb5d2c3edffa80c30932ab6c7ffd0d8afafc7f3cc1864b6bf80006192300da90610018c369310198d64196f1450001450001450000000000000006c06c06c0000000c09c090002402403030f00000858500505044c0015415415400000079e7800048486c00000000000529e000000a1a100141452bc0011180000000f00f0218405144b009300000c3028a280000000000db000006009048078001028a0c00a2a800000378000a360000000000de000006005050f0009800001e0181028a301600030805555145003fdb0049a4c00000575800155407e05ac0003f0002b2b0000770000000aeb007e000510c2028ba5804980001866c9028d816001b2815803800030f66e808610144b0498000cc81461600642b038003ce0000000000000000186000186000186000000000000000000000036036036000000000000001e1e1e00666000000006006006000000000000d8d8d80000000003def01b6000006060600000000333000001ffe1f80006186012406d82a1f9c00000000c00030c00000000000c06c0000000c3c13000000300300000006c6c6c0000003def0db000181800003330003ffcfc00c3048db157ee00000001860000000301b000000c3c260000600031b00037960060600006601ffff8186126cbff0000030c0000003600030f26000c000d8037ac030030ff86192dafe0001860120360a1e600608d8af606133f865bc00000000000000000000000000000036c36dbd9bd9bd86d86db66f66f66cfcffc3c3c000003c3c3c00000000000000000000b2de79ef6f6dbdbdbfffc30c0007bde0001292bafafad6bf7bdddffffed803ffc3f0000c30c00000db0003f380000000000000006dbcdec36d9ecd9fe780018780000000000001ef3dfedededff861807bde0003aebeb3fdefffff6c7ff9f80186001b600fdc00000000005dbdbf67b37fe78018780000000def7b7e606f03fafaffdefffdbffff030c00d83feb945575aededf6fffd061e4d955b7bfffa6f5fd7fbfdff0c325b5fc00030c00006c003cc00c01b01ec0c063f0cb7fe28a2fe28a28a28000a28000a280076df6db603603600000000000000001f9ff8787800000000003be667bafba8aa0aa0aa7ffbcf3dedec363637ffe00006b4f7bff0000000000002d7ef7bb8ccff00007ff800000000037b6d9b7e007e0fc5145140145000edb61b0000000003fcf0000007b3f154550553bde7bf1b1b1bfc0000ef7bf8000000007fbdcccf800fff0000001edb6f01f87eeaebaa8a7fffb7ecf66ffcf0ebaff67aeaa7fdef6fcc3ffa7f5f5ffbdfffb7ffffd75fb7fd7fc00000005dbdb6cdef00c3c000006f5b760de0faff7fbfe1860361f80000037b6cdf80780003db783c75fbf7e18670051450051450000000000000000000db0db0000000000490490000000003f3f0000001515000000770000450450000000002cb000000000000003ffc00000000007e0005050000005ac000000007e0000000f0051400006c000003c0003000a28a28028a0001b6c360024904807f9e02a8a0f6002a8aa0aa07bcf003636360000001ef78000145050ff781998001ffe002a8a3d86d803f00110145000146c00000007f9e00001ec0515437818d8001bc000000ff783300fff00000f6360fc0028a000a3600000de00006c02a8de06c01bc0007e187e000366c3c1450006c0000f000c154786c07800f18f00ccc0145140000005010c25010c25010c20001b61a41a41a400036c324324324007e6060600000000000006661140004424424420165145007b69696901fe186000000001b6009494949405a94a0eeee1f6c000000000000000012400002a0000028028084a02184061a0d2030c8648330c0000001300882212210528aff4b4b4bfc30c000000db0925250aa57eeefb60000000000048001500004105010c20a1a4632192330c000002610442257ad2f300016a9494aa57ddec000000001200a0014028a2850d2636cce800000422895fb7d00014a55ee000000000000000000120000a0000000800a0000102000003f14517f14514514000514000514003b6fb6db01b01b006d800302702702400fcc0c0c0a8021616141d113dd7dd4550550553ffde79e00f612121203f000001a5294380128028686840b52941c4443800000003f280861843490c92300003fe28a28a00a280076db0d8030c0e0486618110c2949f8aa2a82a9def3df8909097e000075295c0028a1a1154ae445c000001f910c252d258001ff7575d5453fffd8c6432466182515293d7553fef5a5e61dad15292954afbbd800004a294bb680091404308a1a486491800004d11092ad2b0005a94abdc00000240500a02184348648c000c884ad2c00d295d8000840028a28028a280000000000000000006d86d8000000000248248000000001f9f8000000a8a8000003b80002282280000000016580001ec0012121207e0000680529470002828000002d6000380444700502aa98028a00003600c0926042a80051451401450000db61b0012482403fcf0154507b001545505503de7801212120000000a5280000a28287fbc0888000aaa0015451ec248015000880a28000a3606607024cc30a18552028aa1bc0848000940550d0aa9411000007f430a912001c014500051b02604a308615201546f02400940a8550800f0c2924018a28003606049842a0aa3c2402850a88070a410000000000000000000000000000000000db0db0db0db0001b61b61b61b6003f3f3f3f00000000000000000000000000000000b2cb2c03dbdbdbd80ffffff0000000000004a4a4a4a02d6b5877770fff00000000000000000000000000000000000000000000030d86d8186c36c19e7e0000000000000000002965ffedededfffffe0000000049292855aff777ff800000000000000000000000000000050db31b0db19e7e0000000000012ff7b7ff800054a4a55afeeff0000000000000000a014514286db1b667e0000021144bfdbfc000a52bf78000000000000000000000000000000000000000000000001fffffff8a28bf8a28bf8a28bf8a28bfffdb7db7db7db6000000000000000007e7e7e7e00000000000eeeffffeebeebeebeebfffffff807b7b7b7b01fffffe0d6b5a1ffe000000000005ad6b0eeee1ffe0000000000000001b6c6db1fe0003ffc5fc517f14517f7dbedb0000000033cfc00000b7ffddf75f75fffffffdbdbdbffffffeb5afff0000000ab5feeefff00000000002dfb6ff001ffbbfebaebffffe6361b633cfd28a96ffbeebfffef6fffed7ea9494ab5fddfe00002514b7dbe000000000050db636ccfc00000000097fb7f80014a57ef000000000000000001b636c7e0000005fb7e0094bee000003fffffc014514014514014514014517ffc36c36c36c36fffc124124124127fcfcfcfcfffc54545457ddddfffc114114114117f2cb2cb000000000003fffffc0000003ffffc14141417eb5ad6000003ffc00000fffc514517b6d80003fc007fff8bf8a2fe28a2fefb7db7f9e4f24ffffffbaeafffffbbeebeebfffffffb7b7b7ffffffd6b5fffedb5b5fffffdddfffd557ffbaebfff6dffabf3c47f14516d7b6c000000679f80002dff7dd7fffdedfffdafc0000156bfbbfc000000016fb7c0187e28a2ebdb600019f8000df7baffff6ffdaf800afde000006f6f03f14517b6c000fc01fdd7ff6ff5c017dc001ec0000000028a28028a28028a28028a280006d86d86d86d800024824824824801f9f9f9f800a8a8a8a83bbb80002282282282280596596001212121207fffff80a52947ff8002828282816b5ac044447ff82aaa9fe00a28a286db04927f8aaf0001401450051450186c36c02090490cf3f045152dc004411411414b2c0000000ffffff00003ffc020a0a2ad60003ffc000ff04514b6003fc0780088028a28286d8024124cf3f05155b808228960003ffc01f80282aad6007f8007e0a2ad80f81c00051451436c024b3f1455b804525801fe01f015583c0e28ad81e18028a286d8249f8ab8229601f8382ac3862b19fffffffc5145fc5145fc5145fc5145fffedbedbedbedb0001b61b61b61b60000000000002a2a2a2a00000ffff75f75f75f75fffffffc000000000000000000000000000004a4a4a4a00000000000000000000000028a28a00000000000001ffe2fe28bf8a28bfbedf6d8186c36c0000011454007feefbafbafffff8000000000000000000000492928000000000000000011450000000000ffddff5d75fffff00000000000000000fdf75ffc000000000000000000000000000000000000000a0145140000000000000000211400000000000000000000000000000a28a0000000000008a000000000000000001fffffe00a28a00a28a00a28a00a28bffe1b61b61b61b7ffe092092092093fe7e7e7e7ffe2a2a2a2beeeefffe08a08a08a08bf965965807b7b7b7b000000000d6b5a0001fe0a0a0a0bf5ad6b0eeee000015554007e28a28bdb6c6db0005503ffc5fc517f14517f7dbedbfcf27927fffffdd757ffffddf75f75fffff000000000000000000000f6dadaffff8000000000003dd75ff800000019e23f8a28b6bdb66361b60000128a801fbeebff80000000000a949400000000000025140000000c3f145175edb636c000a2a01bdd7fe000000014a000000145000001f8a28bdb636c00541eebf8000009400001400000000001451401451401451401451400036c36c36c36c00012412412412400fcfcfcfc00545454541dddc00011411411411402cb2cb000909090903fffffc05294a3ffc00141414140b5ad6022223ffc15554ff0051451436d82493fc5578000a00a28028a280c361b601048248679f8228a96e002208a08a0a597ffb7b7b0000007d6b4000010505156bfddc001d55000228a5bf6c01a8000440145141436c012092679f828aadc041144bfdec001da000141556bfb802aa8005156fb02a000028a28a1b601259f8a2adc02292ff600da000aafc1501456f60a001451436c124fc55c114bf60340157c2815e27ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000007fffffffffffffffc0000000000000001fffffffffff0000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000003fffffffffe000000000000ffffffe00000007ffffffffffffff800000000000000007ffffffe000000000000000000000000000000000000003fffffffffffc000000000007fffff80000000000000000000000007ffffffff800000007fffe0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000007fffffffffc000000000001ffffffc0000000fffffffffffffffffffffffffffffffffffffffc0000000000ffffffffc000000003fffff000007fffffffffffffffffffffffffffff00000001ffff00003ffff0000fffffffffffffffffffffc00000fff8003fe01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000001fffffffffffffffffffffffffffffffffffffffe0000000001ffffffffffffffffffffffffe00000000000000000000000000003ffffffffffffffffffffffffffffffffffc0000000ffffffffffffffffffffffffffffc0000000fffffffffffffffff00000000000000000001fffffffffffffffffffffffffc000001ffffffffffffff0001ffffffffffffe000000000000000ffffffffffffffffffc00001ffffffffff8003ffffff0000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000003ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffe00000000000000000001ffffffffffffffe0000000000000000000000000000000000000000000000000000000003ffffffffffffffc00000000000000003fffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f80001f80001f80001fffffff803803803803fff803803803803fff81818181fffe7e7e7e007777001f81f81f81ffff8e38e3fe0e0e0e0ffe186187ff39ce036d81f9f9f9fff9ce73fddddfdb6fe6660550000000000000000000000000000000ffffff00003ffc0000fff000fffff00fc0303c0ffffc8c7fc30707ff0c30ffdce036c19e7ffe99feddfdb7ecc0a80000000000000000007fffff807ff8003ffc00ffff00f8007ff87e03fc0ffc1c19fff99febfafe6050000000000000ffffff03ffc7ff8fffc0380fff1f9fe7fc183fcfbdf080000000000000000000000000000000000000000000000a28a3fa28a3fa28a3fa28a3fffffffdb7db7db7db7fff6d86d86d86d80005454545400000000000000000abfabfabfabfffffffffffd616161600145145000000000000000000000000000000000000000000000000000000000000000001451451451ffffffb6db7ffb6db6000aaa0000000005757d5fffffffffa8b0b000a28a0000000000000000000000000000000000000000000000aaaafffffffffff56d8002aa00000000aafffffd5802a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e00007e00007e00007ffffffe00e00e00e00fffe00e00e00e00fffe06060607fe00000000000000007e07e07e07fffe38e38ff83838383ff861861fe00000000007e7e7e7ffe739cff7777f6dbe00000007fffff81ffe3ffc7f9fe78000000003fffffc0000fff00003ffc003fc00000000c0f03ffff231ff0c1c1ffc30c3fc0000000679fffa67fb77f6df000003ffc0fc7f8fcf9c0001fffffe01ffe000fff003fc00000001ffe1f80ff03f000067ffe67fafebe00007f81f1e39e603fffffc0fff1ffe3fc000003ffc7e7f9f8000ff3ef7007e071c665fffffffffffffffffffffffffffffffffffffe8a28fe8a28fe8a28fe8a28ffffffff6df6df6df6dfffc0000000000000000000000003f3f3f3f003bbb82afeafeafeaffffffffffff0000000000000000039ce701b6c0fcfcfcfc00e739c0eeee0db600000000ffffff03ffc7ff8ff00005145145147fffffedb6dffe0000000000007ff807e15d5f57ffffffffe00000000000006e701b60cf3f004ce06ee0db0000007ff81f8ff1f8002aaabffffffffffc00000000007f807c2abfffff0000001e0e0cfc00ce05c1600000ff03e3c700007fffff81ffe3ffc7f8000007ff8fcff3f0001fe7dee00000000003fffffffffffffc003fffffffc03ffffc0000000000000000000000000000000000000000000000000036c36c36c36c0002a2a2a2a007e7e7e7e007777001f81f81f81f8000e38e3800000000000000000000000000001f9f9f9f801ce73800000000000000001fffffe07ff8000000000000000000000000000000001b6db00055500fff00fc0303c0fc0008c7000000000000000000000019e7e0099c0000000000000fff03f0000000000007fffff807ff80000000000000000007ff87e0000000000000000000000000000000000000000ffffff03ffc000000000000fff1f80000000000000000000000007ffffffff800000007fffe000000000000000000000000000000000000003f00003f000000000007007000000000007007000000030303030300fc1110e00000000003f03f0000071c0000001c1c00000c318c60e12460000003f3f0000738003b801b3330c5480000fc0007000e00c030400000000000007e00000038000000e00006001f807000001f81f800e380000e0e000186460e123000fcfc039c03b80da618a407e00e01c060c2000000003f000070000038000601f80e0003f01c003801870603f3f039c771b30c48fc03870c310000007e0003800700607e0e007e0701c0c70c1f873998bf038e33200003f0070070303103f1c1c3193f3bb37fffe00145000145000145145147f45147e06c06c06db6fb6f207207206000db143434200a8181819f800445c055055055157f57ef3cf7ffc1c1c1802c430c2028c6338049605050507e006318e0444704930000000000001f8000e001c019f8700000a28a28a28fc01b6db792001b62a01500fc007028aaabfabf6ffff860c016218405133804b0451f80267024704980000000fc01c0380ce18155545147e7fb6f4006d8a0150fc00e05557effc058814703067e006702e0b000001f8070e1984028a28fc0db7124e2ac000002afc7e53958000ff3ef70000000000000007e00e00e07f9c07e38387cc7e777900000c3000cc3000cc3000c00000030c301205205204000921261261261b600015151515002b2b2b3f003bbb800f00f00f00fc00061861c00000000000000000000000000000a0a0a0fc00c631c06660049000000000a28a3f036dc36c054000018618000006186024800490926d8002aa8055f807e0181e07e000463800000000000000000000008a3f004ce026004800000055f81f8580a00000003cf3cfc036dc0000000000000000003ffc3f000000000000000000000000000000000000000051451f81b6e1b602a00000055f8fc58140000000000000000000028a28ff6ddb6150002afff585000000000000000000000000000000000001f80001f800000000003803800000000003803800000018180000000000000000000000001f81f8000038e0000000e0e000006180000000000000001f9f800039c001dc00d8000000000007ff803f007e0781e300000000000003f0000001c0000007000030000000000000fc0fc0071c00007070000c300000000007e7e01ce01dc06c0000003ffc7e0fc3c79800000001f80003800001c00030000000001f80e001c00c00001f9f81ce3b8d800007ff9fbf79ec000003f0001c00380300000003f0380e060000fc39cc01ffffffff80001f8038038181881f8e0e18c9f9dd9bffff000a28000a28000a28a28a3fa28a3f036036036db7db700000000000000000000000000f0f0ffcfc333ee2a82a82a8abfabf79e7bffc000000000000000007bdfce36f6e8e8e83f3ff7bc73e663bed9bfff00fc00000fff007e00fc0f000000005145145147e00db6db800000000000007ff83f145555fd5fb7fff80000000000000dfce37b6e8fcfff39f63becdfe01e007ff8fc1f878000aaaa28a3f3fdb7000000000007ff87e2aabf7fc0000003f1ef3f3ff39f77dbf00c0fff3f7ef007f45147ffedbf927f57ffe7ef57fffe9faff3dfffffff9bffffffff00003f0070070300003f1c1c3003f3bb03fffe000000000000000000000000000000000000000000001b37b37b36db0db1ebebeaa8a95f5f5ff9f9fffdc7f87f87f807e07ef3cf0e38d8d8d80000a28a000f7bc006d81d1d1d07e7fef78e7000000001ffe01f851451fffb6fc000001f8700000000000000000000000db36db63f5552afff3fe3cff03f03f6f1c7146c0000514001bc006c0dd1f9ffe738000000fc03c2afffff80000e181fffe79e7e7fb6e0db6d805550fff0fc7fffeff8b581547e3c07e7e0738ee3600001ffe7efde00fe8a28fffdb70000003ffcfdeafffe00007e783f0e73007ffffff8145147fb6e00001f9d57ff8001cc7e77607ffe000030c00030c00030c00000000000002402402400000006c06c06c00000014141400003c3c3c0000ccc0000000000000000000000001b1b1b000014514001ef7800db000000000000000000666004903ffc03f00000000000036c0543f0e00000186186186000092490006db6c00aaa01ffe0fc000007e07e0038e000000000000000000000003f3f00e700000000000001ffe3f000000000000000000000001b6db00aaa1ffe1f8000fc07000000000000fcfc0e70000000003ffcfc000000000000000001b602a7ff9f801f81c000000007e1c0000ffffc0000000000001b6153f380fc7000000fce000ff8000000000000000051400051400051400000001b01b01b012012000481c8185050050d08000078606001910000001541541540003cf3c48480107065140430800f6300690000741414001e318031100c9007800600000000000000000001e3000000028000a28000180d80120903028a10030c04802a8aa0aa03de78a0083832808610f630348745050798c3110648f00300000000000007980050005140181b048240c28a1030c09051541bc420c884d8579414798da26978060000000001ec3000a280c0d881210a0c30932a86f24894d8afa3f73bcc0000000000000000000000018800000000c800001a0000c0030cc0030c00000030c00330c003812812000481481192192d9b4984983535f554542a2aafacac77fee3303303fc03c03c5147861848486c00005145000529e0036c00000e82828003c6366019ec0900f000c00028a28036d206e850c0980001860061800700482408d9269307aaa855758ff1e7f81e01e378c30a36000028a000de003600e8a0a0f31b019e049e006055143da0dc2b040ccfc30f3c2b936049a4c02aa857587e3fffc7f85ac0aa3f1e028280318441200000a283648a0006001450181b6903d42186126550dea0e85b141406210000000003f000a28036903a10c22a87a0e1622832200000e0001860001860001860000000000000120120120000000360360360000000a0a0a00001e1e1e000066600198198000006006514002089090d80000a28a000a53c006d809898000606a5002122300248155e01f81860018690252602a1587000000c30c30c30000492480036db60055500fff07e000003c03c00186000000000000000000000001e1e006300000000000000f3c1b0000000006606180062890209349805550aeb0fc0007803000000000000505006306612000014506c6ca0050c3000d44810930152bacfc00f00c00000000280c31005146cda80618006902930a959c0783000000506320519a00000000000000028a00028a00028a00000000d80d80d8000000000000000000000000000003c3c3c00ccc000000aa0aa0aa0001e79e000000000000000000007bde036c0003a3a3a000f7bc0199806d803ffc3f0000000000000000000000000000140005140000c06c0000000000000018782601545505501ef3c000000000000007bde1b63ae8e83fde199836c7ff9f80000000000000000280028a00c0d80000000000018784c28aa0de00000006f2ffa3a3fdef33dbffff0000000000018005140606c409085061e4d954379244a6f5fd1fb9dff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db0db6cdecdecd9f9ffafafa951557d7d7bbffff987981fe1fe1fe69a3cf3dedec363637ffe28a2eb4f7bff6d8000747474001ef7800000000007ff87e001451401b600000007e7000000000000000000000006db3d9b3fdf52abaf7fff3fcff0ff3bde7bf1b1b1bfc5145ef7bfb6c75d1d07fbc0000000fff3f2a8a1ec00001fbfe67e1879e75c9b7ecf66ffdf5ebafffffffe7fdef6fdd7fffff4747fbde67b7ffffd147b64d7fc3000a280c0d80000000c3c9b2a86f00000debfa3f73bfe0000000000051401b000000799543c0003df47b37e000000f3cf00f3cf0000c30000c30000c30db0db0090090091ff1ff01b01b01b3f3f0505053f3f0f0f0f7733300000000000000000000003dbd86c6c6fffc5145d69ef7fedb000000000000000077199fe49aafffffc00000000001b36fd5affe01e79e78679e1861b6cb648fff7fb67fbea7fffeff807f9fe1fe07bcf0036363600a28a1ef786d8fff3f0ff781998249ffe7e7f9e3d86d8abf7000000000000000fd9ecdffbebd75fff0f3fc37818d8229bcbfe8e8ff780000fffffa28f6000ff8000000000006d9bdeb5d7ff67f8de06c15bd7f47e007fe8a36003f000000000d9bf5aff3fc786c57be8f00fe8c0e00000000000000018600018600018600000001201201200000003603603600000a0a0a00001e1e1e00666000000006006006000082080000d8d8d8000a28a003def01b6000006060600042100333009201ffe1f80006186012406d82a1f9c00000000c00030c00010090000c06c0041400c3c13000000000000000006c6c6c0145143def0db000000000003330493ffcfc0000000db157ee00000001860001200301b004140c3c260000000031b04537960000000006613ffff8000006cbff0000030c0009003601430f260000000d82b7ac000031ff80000dafe0001860120360a1e600000d8af600033f801bc0c30c0000003000c33000c33000c3049000204a04a0480006d864864864800fcd4d4d400a8a8a8a81dddc003cc0cc0cc0cc00d1451400f612121203f145141a52943b6c00000000000000000199806d800000000000000000001240a80000180180066001860820502406190c90669a8451516ff998660661d4a29f8909097e28a2f5295db60000000000199836c00000000000024854000c3300c30c128490c64324669aa5152dff3cc3b4f5a5eebdafc0000000000000000000000000000000000000000409085000000000001244a00000000000000000000000000000009028000000024280000000000000079e78079e780006180006180006186d86d8048048048ff8ff80d80d80d9f9f8282829f9f878787bb999f980000660660666801451401ec24242407e28a2834a52876dd800262626500a52838888724855551ff8006186409219246a954f00f3cf3c33cf0c30db65b247ffbfdb3fdf53ffff7fc0330cc0cc02945001212120051450a52836c59616055280888124aaa3f330c1482485553e601e0018650c0918c8648cd354a2a5b861981280848114945800000001e67b000000000064d0021c0030c860490c923528a9ba3304a0240a94b000073800000049406001864090c91a95399828242a9800330000900000000000000000c30000c30000c300000000900900900000001b01b01b000005050500000f0f0f003330000000030030030000410400006c6c6c0005145001ef780db000003030300021080199804900fff0fc00030c30092036c150fce0000000060001860000804800060360020a0061e098019866066029450024242400a28a14a506d84d3130552811102495547e1986148490aaa700000000c30000900180d8020a061e13030cc128109022928b54c4c55282209aaafd30c52245ab800001860004801b00a1879321984a04815296a62a10d5cc312496b0000c300901b050f30cc28485534c511acc49a00000000000000000000000000000000000000000000000036c36c36c36c007e7e7e7e00545454540eeee001e61e61e61e60069a69a007b7b7b7b01fffffe0d6b5a1ffe0000000000000000000000000000000000000000000000000000000000000000000000000000030d86d833cfc228a8b7ffccf30f30fad34ffdbdbdbffffffeb5afff00000000000000000000000000000000000006198061860942486361b633cfd28a96ff9e61da7ef6fffed7e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc03cf3c03cf3c03cf3c03cf3fffc36c36c36c36fffc7fc7fc7fc7fffcfcfcfcfffcfcfcfcffddddc000000000000000000000000f6f6f6f603fffffc1ad6b43ffc00000000000000001dddc3ffc2aaa8ff000000000000db63fcaa7fff9ff9e7fe79e7fefb7db7ffffffffffffffffffffff99e61e61f5a69ffb7b7b7ffffffd6b5fffecb0b0ea94fdddfffd557ff9861a4f6dffabc000000000000000c6c36c679fa5152dff3cc3b4fdedfffdafc0000000000000000000000000000000000000000c6d99f9454df7986d3f6ffdaf8000000000000000000000000006d8fca9fcc34f6ff5c00000000000000000079e78079e78079e78079e780006d86d86d86d8000ff8ff8ff8ff801f9f9f9f801f9f9f9f83bbb8000678678678678059659601fffffffe07fffff83ffffc7ff8027a7a7a7816b5ac3fffc7ff87fff9fe01e79e786db1ffe7f9fef0003c03cf00f3cf0186c36c0e3f1ff0cf3f0cf3f2dc000000000000003ff6f6f6fffffffad6bffc0000000001fbbbfffaaaff0000001edbff5780198079e78286d98fc7fccf3f4f3f5b80000001fbdbfffb5f800000001f77fd557e0000076fd5c500f3cf1436d8ffb3f3cfdb8000007edffb5f00007beae00006df58079e786d8ff9f9fb80001edfeb8003bd600ddffffff00f3cf00f3cf00f3cf00f3cffff0db0db0db0dbfff1ff1ff1ff1ffff3f3f3f3fff3f3f3f3ff7777000f30f30f30f30034d34d000000000000000000000000000000b0b0b0b005294a000000000000000000c30c3012480000000001ffe7fe79ff9e79ffbedf6dffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000030cc030c304a1240000000000000000000000000000000000000000000000000000000000000001406186050920000000000000000000000000000000000000000000030c301240000000000000000000000000000000000001e79e01e79e01e79e01e79e0001b61b61b61b60003fe3fe3fe3fe007e7e7e7e007e7e7e7e0eeee00019e19e19e19e0165965807fffffff81fffffe0fffff1ffe009e9e9e9e05ad6b0ffff1ffe1fffe7f8079e79e1b6c7ff9fe7fbc000f00f3c03cf3c061b0db038fc7fc33cfc33cfcb7ffccf30f30fad34000000000000000000000f65858754a0000000000003cc30d200000000006601e79e0a1b663f1ff33cfd3cfd6ff9e61da000000000015616154a000000000586148000001403cf3c50db63fecfcf3f6fbcc36800000002b0a8000061848000001e79e1b63fe7e7efe61a00000161400061003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000001fffffffffffffffffffffffc0000000000000000000000000000003ffffffffffffffffc000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000003fffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc000000000003ffc000000000003ffc00000003fc00000003fc0003c000000000003ffc000003f00000000ff000000fc00003e001c00000003fc00003e0001e001c0003c03ffffff03ffc7ff8ff3fcf0000000007fffff80001ffe00007ff8007f8007f81e0000001ffe0007e000007f80001f8003e00e0000ff001f001e00e00781fff81f8ff1f9f380003fffffc03ffc001ffe007f807f83c03ffc3f01fe07e1f1c003fc01f03c1c03c3ff03e3c73cc07fffff81ffe3ffc7f81fe3c7ff8fcff3f1f39fe7dee7bfc0e38cc800000000000000000000000000000000000005145005145005145005145007fffffed86d86d86d87ffc904904904907ffd45454547ffe7e7e7e7ff7777d405405405407fff1c71c7f41414141ff451451ff39ce7f6db9f9f9f9f801ce7381dddc1b6c199982a8000000000000000000000a28a28a28ffffffdb6dbffe4924fffaaafffffffffe8a82a03fff738fe8a0a0ffa28a3fdce7f6dd9e7e0099c0ddc1b61330540000000000000055557ffffffffffd493ffeaaffffffffd57fffff53feafffff99f8019c0b82c198280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3cf00f3cf00f3cf00f3cf00ffffffdb0db0db0db0fffff8ff8ff8ff8ffffcfcfcfcfffcfcfcfcffeeeef03f03f03f03f0001c71c7001c1c1c1c0030c30c018c6301248000000000000000000000000000000000000000000000000000001e79e79e79ffffffb6db7ffffffffffffffffffffff860781f800118e0060e0e0018618046301240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffe000000000001ffe000000000001ffe00000001fe00000001fe0001e000000000001ffe000001f800000007f8000007e00001f000e00000001fe00001f0000f000e0001e018000000000000000000000000000003fffffc0000fff00003ffc003fc003fc0f0000000fff0003f000003fc0000fc001f00700007f800f800f007003c0c000000000000000001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e18000000000003fffffc0fff1ffe3fc0ff1e3ffc7e7f9f8f9cff3ef73d800000001fffffffffffffffffffffffffffffffffffffe8a28028a28028a28028a2803ffffff6c36c36c36c3ffe482482482483ffea2a2a2a3fff3f3f3f3ffbbbbea02a02a02a03fff8e38e3fa0a0a0a0ffa28a28ff9ce73fb6dc00000000000000000000000000000000ffffff03ffc7ff8ff3fcf5145145147fffffedb6dfff24927ffd557fffffffff4541501fffb9c7f450507fd1451fee73fb6e00000000000000000000007ff81f8ff1f9f3aaaabffffffffffea49fff557fffffffeabfffffa9ff57ffffc00000000000000000ff03e3c73cc07fffff81ffe3ffc7f81fe3c7ff8fcff3f1f39fe7dee7b000000003fffffffffffffffffffffffffffffffff000079e78079e78079e78079e7807fffffed86d86d86d87ffffc7fc7fc7fc7fffe7e7e7e7ffe7e7e7e7ff7777800000000000000000000000000000000000000000000000001f9f9f9f801ce7381dddc1b6c199982a9fffffe07ff8fff1fe7f9ef3cf3cf3cffffffdb6dbffffffffffffffffffffffc0000000000000000000000000000000000019e7e0099c0ddc1b6133054fff03f1fe3f3e700007fffff807ff8003ffc00ff00ff07807ff87e03fc0fc3e3800000000000000000000000000000ffffff03ffc7ff8ff03fc78fff1f9fe7e3e7000000000000000007ffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f03f03f03f0001c71c7001c1c1c1c0030c30c018c63012483f3f3f3f0039ce703bbb836d833330553fffffc0fff1ffe3fcff3c000000001fffffe00007ff80001ffe001fe001fe0780000000000000000000000000000000000000000000000000000000000000000000000000000ffffff00fff0007ff801fe01fe0f000000000000000000000000000000000000000000000001fffffe07ff8fff1fe07f8f0000000000000000000000000000000fffffffffffffffff000000000000000000000000000000000000001451401451400000000001b61b600000000012412400000015150000001f9f8001dc000000001501500000071c00000050500000145000039c006d818180007f8c6007888079207998075080001f8000e001c01806080000a28a28a280001b6db0004924800aaa00fff07e0000a80a8000e38000282800028a0039c03698001fd803c807903b00e840fc01c0380c18415554514007fb601249200aaa0fff0fc55500fc14a02a87e3d8007f803c0f0780709f8070e1862028a28000db012402a00fc1c2a007050140e18c03084310000000000000000000000000000000000000000007ffff0c00030c00030c0003cf3c03cf3c024024024036c36c3603603603fe3fe3c3c3c3f3f2828283f3f3333b8f00f00f000000fd8618007383838000730c3000d8c60069204a0a0a0fc00c631c0888e09260cccc154a28a3f036dc4938ab3fcf61861e79e79e7804936db61b6ffffc7fffe55ffe7fc61e000007e9800e61c0003986001a60069028a3f004ce048e09309982a55f81f8a7159f380003cf3c00036c0001ff0007e007e03803f003801f00781c180000000000000000000000000000051450001b6024805401f8385400e0a0281c307e1ce6190000000028a28036c2482a3f3aa038a0a398fceecd00000007e00007e00007e000000000001f81c01c01c00000381c01c01c000003860606000186060600019110081e01e01e01f8000c30c3800e0e0e0e0018618600c631809241e1e1e1f8018c6381dddc1b6c199982a9e79e7e06db8fff1fe7f9e000000000ffffc000003fe00000ff8000fc000fc038000000000000000000000000000000000000000000000000000000000000000000000000000079e780006d80003fe000fc00fc070001f80e001c00c060800000000000000000000000000000f3cf00036c07fc0fc03f07003f0380e060610000000000000000079e7806d87fc7e7e701f8e0e18c80000000000000000000000000000a28a00a28a00000000000db0db0000000000920920000000a8a8000000fcfc000ee000000000a80a80000038e000000282800000a280001ce00360000000000000000000000000000000000000fff007e00fc0f03c600005145145140000db6d8002492400555007ff83f00005405400071c0001414000145001ce01b0000000000000000000000007ff8fc1f878f30aaaa28a003fdb0092490055507ff87e2aa807e0a501543f1e000000000000000000fff3f7ef3dff451401fed87920f51ffe7ef501f8e83a3f3de078c679bffffffff00000000000000000000000000000000000001860001860001860001e79e01e79e01201201201b61b61b01b01b01ff1ff1e1e1e1f9f9414141f9f9999dc00000000000000000000000000000000000000000000000001d1d1d07e7fef78e7ccc77db37ffe67fad1451fffb6fe49fd5fffff0c30f3cf3cf3c0249b6db0db7fffe3ffff2afff3fe000000000000000000000000000000000000dd1f9ffe73ec77d9bfccfd6afffffd3fafffe1fffe79e007fb601ffff80fff0fff0fc7ff80fc1ff83fc7e3c07e7e0738ee3606629ffe7efde7bfe8a2803fdb0f241ea3ffcfdea03f1d0747e78000000007ffffffff451401b6124151f9d501c5051cc0000007fffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0ff0ff00fc0fde79e1c73f3f3f07073cf3c30def78c6db27f3f3f0fcffdef1cfffeefff6fffccff5f3cf3fff6dfffffffffff80001ffffffffe0003ffff000ffffc01ffe01ffe0fc000007e07e0038e0000383800061800c6012003f3f00e700ee0360198281ffe3f07e1e3cc3fffcf3c00ff6c03ffff01ffe1ffe1f80000000000000000000fcfc0e71dc6c0cc53ffcfdfbcf7ff9e7807fb61ffe3fe7ff9f8000000000000007e1ce619fffffffffcf3c036c3fe3f3f380000000000fceecdffff80000000000000000000001f80001f800000000003803800000000003803800000018180000001818000880000000001f81f8000038e0000000e0e0000061800018c0048000001f9f800039c001dc00d8001980a00007ff803f007e0781e3000000000000000000000000000000000000000000000000fc0fc0071c00007070000c30018c024007e7e01ce01dc06c0330503ffc7e0fc3c79800000000000000000000000000000000001f80e001c00c06081f9f81ce3b8d8198a7ff9fbf79ec00000000000000000000000003f0380e060610fc39cc33ffffffff8000000000000000001f8e0e18c9f9dd9bffff000000000000c30000c30000c30000000000900900900000000d80d80d800000f0f0f00000a0a0a000cccc00c000003c03c082001863030000e0e30c0030c8400c648120000e82828003c6300622019200f330d40028a28036c04902a0fce06186180186000024904800db61b007f9e055140f660001e01e04030c6000707180061900c64090e8a0a0f3186220c91e666a55143d892153f70cc0c30000289000d86c0079e051406c30c00480c601982414028280318441203314a283648a3d80000000000000000000000000000000000001e078c679800000000000000000000000000000000000c0c44c8000007e00007e000000000001f80001f8038038000007007038038000007007060600018186060001818880446606607f8078078a28f0c31b1b1f83839e79e186a53c636d936161f878794a78c6eef77ffb755e67fae1879e7926db6fffff5ffc0000fff03ffc00001f8fc0007e3f000f3c00f3c06c000003c03c0018600001c1c00030c0063009001e1e0063007701b00cc140f3c1b03f0f1e61981860000512001b0d800f3c0a280d81e7806c07380cc36140505006308824066294506c9147ba30c00028900db01bc28a0d8cf01b09c263628280c420cd146d257f860001201b01e1418780c1c18c4506446d1a5c0000000000000000000000fc0000fc00000000001c01c00000000001c01c0000000c0c0000000c0c000440000000000fc0fc00001c700000007070000030c0000c60024000000fcfc0001ce000ee006c000cc0500003ffc01f803f03c0f180000001f8007e00000e070000381c001860018602400000780780030c0000383800061800c6012003c3c00c600ee0360198281e783607e1e3cc003c003f000c0e000e07001860186048000f006000e00603040f0f00c61dc6c0cc53cf0d9fbcf618007e00607040e08606184801e018070303087818e619f3cdbfffc003f000e00e0303080f06070c64f0cecdf37f8000000000006180006180006180000000004804804800000006c06c06c00000787878000050505000666000000000000000000000000000000000000000000000000000000747474001ef78033300db007ff87e001451401b602481507e7030c30c00c30000124824006db0d803fcf02a8a07b000000000000000000000000000000000000075d1d07fbc33306d8fff3f2a8a1ec490a9fbfe60618000744807ec3603fcf0e8a0f678600641e303cc321a7f4747fbde67b7ffffd147b64d7fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f30f303fc3fc3fcd3479e7bdbd8fcfcffffcf3cfd69ef7fedbb0b0fcfcfca53def777ffffffaaffffff0c3cf3c936db7ffffaffe07fffff81ffe0003ffc7e00fff1f807f9e07f9e0f6007f9fe1fe07bcf007e7e7e01e79e1ef786d8fff3f0ff787ff8ff9ffe7e7f9e3d8ff9fbf7fcc0c30000e8900fd86c07f9e1d141ec000000000000000000fe8e8ff7bccf6fffffa28f6c9affd186000144806d80de14506c00000000000001f47ee77fe8a3692bfc30000900d80f0a0c0000000000e8f66fe8d2e000000000000001ffe001ffe001ffe00000007e07e07e00000007e07e07e00001e1e1e00001e1e1e006660000007fe7fe7fe000fbef80001f9f9f8001e79e003def01b60001fffffe007fff00fff03fe01ffe1f8007fffe07fc0ff87e1f9c00000000000000000000000000000000000000000000ff3fc3fc0f79e00fcfcfc03cf3c3def0db1ffe7e1fef0fff1ff3ffcfcff3c7b1ff3f7ee000000000000000000000000000000001e7f86f073f0cf3797ff9f9fef7fffffffffe79edfffff000000000000000000000000cff1bc9fa7b7affcfdfffff9e6dfffe000000000000000007f8f1f9ef7f9effff9bfff000000000000fc0000fc0000fc0038000007007007038000007007007030000c0c0c30000c0c0c201110003cc0cc0cc0cc00d1451400f636363603f3cf3c1a52943b6c02c2c2c2c014a5281dddc3ffc2aaa8ff030c30c04920db63fcaa781f81f8007e00000e381c0038e07001986019860290019866066014a2801b1b1b0079e7852941b62cb0b02a941ddc3fe5551f99860a436c7ea9c00000000000000000000000000000003c300320f181e6190d00000000000000000000000000000000000000000000000000002600482c0b090a000000000000000000000000000000000030020c0c21000000000000000000000000007ff8007ff8007ff80000001f81f81f80000001f81f81f80000787878000078787801998000001ff9ff9ff8003efbe00007e7e7e00079e7800f7bc06d80007fffff801fffc03ffc0ff807ff87e001ffff81ff03fe1f87e7000fc0fc003f000038e07000e381c00cc300cc302900330cc0cc029450036363600f3cf0a52836c59616055283bb87fcaaa3f330c1486d8fd53987801f800260e018e0700cc304c30520619812818d833c945d58585529f77fd557f6185276fd5cc03f000307010e023030c1223304a26c9e94bac2a7beaf86126df581f8000e00e018182198286c7a9d853bd784dd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f30f30f30f30034d34d003dbdbdbd80ffffff06b5ad0fff00b0b0b0b005294a077770fff0aaaa3fc0c30c30124836d8ff2a9fffe07e001f80001f8e07007e381c01e6181e6181a47fe67987987d69a7fedededfffffff5ad7fffb2c2c3aa53f777fff555ffe618693db7feaf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffe07fffe07fffe07fffe0003fe3fe3fe3fe0003fe3fe3fe3fe007e7e7e7e007e7e7e7e0eeee001fffffffffffe07fffff807fffffff81fffffe0fffff1ffe01fffffffe0fffff0ffff1ffe1fffe7f81fffffe3ffc7ff9fe7fbc000000000000000000000000000000000000000000ffccf30f30fad34ffdbdbdbffffffeb5affff65858754a7eeefffeaabffcc30d27b6ffd5e00000000000000000000000000000001f9e61da7ef6fffed7f5616154a7ddff555fd86149dbf57000000000000000000000001bcc369fb7fed7eb0a9efabe1849b7d600000000000000001e61a7b7faf614ef5e13740000000ffffc0ffffc0ffffc0ffffc0007fc7fc7fc7fc0007fc7fc7fc7fc00fcfcfcfc00fcfcfcfc1dddc003fffffffffffc0ffffff00ffffffff03fffffc1ffffe3ffc03fffffffc1ffffe1fffe3ffc3fffcff03fffffc7ff8fff3fcff7fff81f8007e00007e381c01f8e0700798607986069000000000000000000000000000000000000000000000000000000000000000000000000033c03f00002c3803381c0198605860520000000000000000000000000000000000000000000000187e000061c013802606181200000000000000000000000000000003f0000380380303020000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005145005145005145005145000000006d86d86d86d800049049049049000054545454007e7e7e7e007777054054054054000071c71c0141414140014514500739ce036d860606060006318c022220249066660551fffffe07ff8fff1fe7f9ea28a28a28000000db6d80024924000aaa00fff00fc28a82a00003738028a0a000a28a00dce036c261800166012202482cc0a8fff03f1fe3f3e755550000007f8005490002aa00ff00f8550007815002a03c1c660006601405066051fe07c78e7980ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e6680000000000000000000000000000000000000f3cf00f3cf00f3cf00f3cf00000000db0db0db0db0000ff8ff8ff8ff8000fcfcfcfc00fcfcfcfc00eeee0fc0fc0fc0fc0000e38e3803e3e3e3e003cf3cf00e739c06db0ffffffff00fffff07fff87ff8ffff0ff3fffffc0fff1ffe3fcff3de79e79e78000001b6db0007fffe001ffe01ffe01f879f87e00006e70079f1f001e79e01b9c06d87fffc03ff83ff87fc7fe1f9ffe07e3fc7e7ce0000ffffff00fff0007ff801fe01fe0f00fff0fc07f81f87c7000ff007c0f0700f0c03f070e30c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff81ffff81ffff81ffff80000001ff1ff1ff1ff0001ff1ff1ff1ff0001f9f9f9f801f9f9f9f801dddc1fffffffffffe001fffffe07fffffff807fffff81ffffe0fff1fffffffe01ffffe0ffff0fff1fffe1fe7fffff81ffe3ffc7f9fe78000000003fffffc0000fff00003ffc003fc003fc0f0000000fff0003f000003fc0000fc001f00700007f800f800f007003c0c003f03807030620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a28028a28028a28028a28000000036c36c36c36c0002482482482480002a2a2a2a003f3f3f3f003bbb82a02a02a02a000038e38e00a0a0a0a000a28a28039ce701b6c3030303000318c60111101248333302a8ffffff03ffc7ff8ff3fcf5145145140000006db6c0012492000555007ff807e14541500001b9c0145050005145006e701b6130c000b3009101241660547ff81f8ff1f9f3aaaa8000003fc002a4800155007f807c2a8003c0a801501e0e330003300a02833028ff03e3c73cc0000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffff9e78079e78079e78079e7800000006d86d86d86d80007fc7fc7fc7fc0007e7e7e7e007e7e7e7e00777707e07e07e07e000071c71c01f1f1f1f001e79e780739ce036d87fffffff807ffff83fffc3ffc7fff87f9fffffe07ff8fff1fe7f9ef3cf3cf3c000000db6d8003ffff000fff00fff00fc3cfc3f0000373803cf8f800f3cf00dce036c3fffe01ffc1ffc3fe3ff0fcfff03f1fe3f3e700000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e66ffffffffffffffffffffffffffffffffffffffffffc0ffffc0ffffc0ffffc0000000ff8ff8ff8ff8000ff8ff8ff8ff8000fcfcfcfc00fcfcfcfc00eeee0ffffffffffff000ffffff03fffffffc03fffffc0fffff07ff8ffffffff00fffff07fff87ff8ffff0ff3fffffc0fff1ffe3fcff3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff00fff0007ff801fe01fe0f00fff0fc07f81f87c7000ff007c0f0700f0c03f070e30c81fffffe07ff8fff1fe07f8f1ffe3f3fcfc7ce7f9f7b9ec0fc71ccdfffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc0000fff00003ffc003fc003fc0f0000000fff0003f000003fc0000fc001f00700007f800f800f007003c0c003f03807030620001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e1807e0e1c61903fffffc0fff1ffe3fc0ff1e3ffc7e7f9f8f9cff3ef73d81f8e399bffffffffffffffffffffffffffffffffffffff0c00030c00030c0000000000000002402402400000003603603600000003c3c3c000028282800003330030030030000000020820000c0c0c00000c30c00021080012403a3a3a00003def00199801b603ffc03f0a28a00036c04900a83f0e61860000000000049000001b6000007e00054000701860000000120001860000061800048001201ba0000fc00d801b01f807854001c0a0141c303ffc000000fc0003fe0001f801f801c0fc001c03e00780e0603fc003e03c0e03c0c3f00e1c30c4051450001b6024805401f8385400e0a0281c318061086203f1c73368a28036c2482a3f3aa038a0a39b031132fffffff8007ff8007ff8000000000000007e07e07e00000007e07e07e000000078787800007878780000666007fe7fe7fe0000007df7c001fffffe0001ffff8007fff003fe07e7e7e00007bde003ffc03fe07ff807e1e79e0006d80ff81f87e1c00003ffff000000007fc00001ff00003f0003f001c00003ffc00003f00000ff00000fc000f800e001fe0007c003c00e00f00c03f00700e03061000079e780006d80003fe000fc00fc07007e007003e00f03830007f803e07838078601f838718640f3cf00036c07fc0fc03f070fc01c1f0783863fcfbdcf607e38e66f9e7806d87fc7e7e77e071f1e737ffffffffff000000000000000000ffffff000000000000000fff000000000000fff000000000ff00000000ff00000f0000000000fff00000003f00000003fc000000fc00001f00038000000ff000001f0000780038000f00300000fc0007000e00c0304000000001ffff8000007fc00001ff0001f8001f80700000007ff8001f800001fe00007e000f80380003fc007c007803801e06001f81c03818310000ffffc000ff80007fc001f801f80e00fff0fc07f81f87c7000ff007c0f0700f0c03f070e30c81ffff8007fc0ff81f807e0e1ffe3f3fcfc7ce7f9f7b9ec0fc71ccdffffc0ff8ff8fcfcefffffffffffffffffffff860001860001860000000000000001201201200000001b01b01b00000001e1e1e0000141414000019980180180180000000104100006060600000618600010840009201d1d1d00001ef7800ccc00db01ffe01f851450001b602480541f8730c30000000000024800000db000003f0002a000380c30000000090000c30000030c00024000900dd00007e006c00d80fc03c2a000e0500a0e18000000000000000000000000000000000000000000000000000000000000000000000000000000fe8a2803fdb0f241ea3ffcfdea03f1d0747e7bc0f18cf37ffffffff451401b6124151f9d501c5051cd8188997ffffffc003ffc003ffc000000000000003f03f03f00000003f03f03f00000003c3c3c00003c3c3c0000333003ff3ff3ff0000003efbe000ffffff0000ffffc003fff801ff03f3f3f00003def001ffe01ff03ffc03f0f3cf00036c07fc0fc3f0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffcf3c00ff6c03ffff01ffe1ffe1f8fff01f83ff07f8fc783fffc3ff3fcfc3fcf3ffcfdfbcf7ff9e7807fb61ffe3fe7ff9fbfe07e3f8fcfcf7fffffffffffffffffcf3c036c3fe3f3f3bf038f8f39bffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffc0007fffe001ffff803ffc03ffc1f80003fffffc03ffc000ffff000fff00ffc0fc01fffe07fe03fc0fc0ff0f03ffc7e0fc3c7987ffffffe01fffc07fffe03ffc3ffc3f1ffffbfe7ffcffdfef87fff87fe7f9f87f9e7ff9fbf79effffffc0fffe3ffc7fcfff3f7ffffffffffffffffffffffffffffffffffe07fc7fc7e7e77fffffffffffffffffffffc0000fc0000000000000000000000e00e00000000000e00e00000000000c0c0000000c0c000000088000f30f30000000000d3400003dbd8000003ffc0000d680007e00b0b0000000a50000770007e00aa000f030c000009001b003c0a03007ff800000000003f000000fc000007800078000c001ff8000000f80001fe000007e0003e000e00fc0000f0007800e01e00607800300e0183040cc0c30000289000d86c0079e051406c30c00480c6019824140e8e80f78cc360ff3ca283648a3dd186000144806d80de14506c980120b02c2429f47ee77fe8a3692bfc30000900d80f0a0cc008303084e8f66fe8d2e000000000001fffffe000000000000000001ffe000000000001ffe0000000001fe00000001fe000001e00000001ffe000000001f80000007f80000007e000007c0003800001fe0000007c0000f00038001e00180007e00007000e006018100000fff03ffc00001f8fc0007e3f000f3c00f3c06c0000ffcffc00fbe0003fffc003ffc03ff03f007e7e01ef00ff03f03fc3c0f3c1b03f0f1e61fe1ffe00079f801f8fc00f3c0f3c0d87fff8ff1fff3ff7fbe1f9f81ef1fe7e1fe79e786cfde7bf3ffc003cfc0df81bc3cf0d9fff3fdfffffffffcfdfffff9e6dffffffe001f81f81e1e19ff9f7ffffff9effff9bfff00003f000000000000000000000038038000000000038038000000000030300000003030000000220003cc3cc00000000034d00000f6f6000000fff000035a0001f802c2c0000002940001dc001f802a8003c0c30000024006c00f0280c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f3030c0003a2403f61b01fe7874507b3c300320f181e6190d3fa3a3fdef33dbffffe8a3db26bff461800051201b603785141b2600482c0b090a7d1fb9dffa28da4aff0c0002403603c28330020c0c213a3d9bfa34b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc0fff0001ffe3f007ff8fc03fcf03fcf07b00fffff3ff07fef80ffffff03ffff1fffc7fc7ff9f87fbc3ffc7fcfff3f3fcf1ec7fcfdfbfff87ff8007e7e07fe3f03fcf0fcf0f67fffe7fdffffffffffffe7e7fbdffffffffff9e7b7fffffcfff000f3f037e06f0f3c367ffcff7fffffffff3f7ffffe79b7ffffff8007e07e0787867fe7dffffffe7bfffe6ff000000ffffff000000000000000000000fff000000000000fff00000000000ff00000000ff0000000f000000fff00000000003f0000003fc0000000fc000007c0000e0000ff00000007c000078000e000f0003000fc00001c003800c0301007e07e001f8000038e07000e381c006618066180a401e67987980d69a01ededec07fffe35ad0ff8b2c2c0aa507770ff95547e6618290db1faa7cf00fc0000b0e00ce070066181618148fcf30ed3f7b7fff6bfab0b0aa53eeffaaafec30a4edfabe1f8000187004e0098186048de61b4fdbff6bf5854f7d5f0c24dbebfc0000e00e00c0c08f30d3dbfd7b0a77af09ba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffc0fc003f00003f1c0e00fc703803cc303cc30348ffccf30f30fad34ffdbdbdbffffffeb5affff65858754a7eeefffeaabffcc30d27b6ffd5f9e01f8000161c019c0e00cc302c30291f9e61da7ef6fffed7f5616154a7ddff555fd86149dbf57c3f000030e009c013030c091bcc369fb7fed7eb0a9efabe1849b7d7f80001c01c0181811e61a7b7faf614ef5e13768a28028a28028a28028a28000000000000000000000024824824824800000000000000000000000000002a02a02a02a000000000000a0a0a0a00000000000000000000303030300000000011110000000000000000000000000000000000514514514000000000000012492000000000000000145415000000000145050000000000000000130c0000000910000000000000000000000002aaa800000000002a4800000000000002a800000a800000000330000000a0000000000000000001f80000000001c0000000000380000300000006000200000000000000000000000000000000000000000000000000249014249014249014000000514500000000000000000242242242000490000000000000000000000000021421421400054000000000888888014000000000000000000141414006000000011102000000000000000000000000000000000492480000a28a0000000001240092000000000000012428002a000000124400a00000000000000114018000009020000000000000000000000028005145000000028024800000000000205400008280000000180600000840000000000000000000a28a0000000490000000000a80001400000030002000000000000000000000000000000000000000000000000000000000000000000000000000000009009009000000000000000000000000000000000a0a0a0000000000000000000000000820800000000000000000000084200000000000000000000000000000000000000028a280000001240000000000000000000000124000000000000000001500000000000000004800000000000000001200000000000000000000000000001500000280000000000000000c00000000000000180000000000800000000400000000000000000000300000800000000000000000000000000000000000000000000000000000000000a28a0000092000000a800280000c00400000002809242809240000009240509240500000000000000004244240009089080000000000000000000000000224224000850850000000009090022220000000000000000002424005050000000220440000000000000000000000000000000005000492012480a00000000202412100000000000001400428428000001401111000000000000002014140000104400000000000000000000000088092405000000090484000000000002085000084400000000505000008800000000000000000012480a0000009080000000010a000220000002800400000000000000000000000000000000000000000000000000000000000000000000000000000001891890002402400000000000000000000000000129280282800000000000000000000145008200000000000000000014a0420000000000000000000000000000000000000492028a0000242400000000000000000000030241200000000000000214500000000000000c104000000000000003042000000000000000000000000002145000448000000000000000a2400000000000014500000000120000000090000000000000000000028a0012000000000000000000000000000000000000000000000000000000000012480a0001210000010a00440000a008000000000000000000000000000000000000000000000000000000000000000000606000000000000000004400000000000000000000000000000000000000000000000000000000000000052800000000000055000000000000048000000005000000000000000000000000000000000c00000000080000000000000000000000000000000000000000000180000000003000000000200000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2400000000a280000009000001200000000001450048000000004800000050000040000400000001408000514500000014049214049214049200000000000000004900021221221200000000000000000000000000450001121121120000000024004848480000000000000000005001212120000000811100000000000000000000000000000000000a00a02428092400000000208442400000000000000220890890000000242424000000000000001048480000111000000000000000000000000104140492000000211090000000000004112000109000000001212000022000000000000000000028092400000212000000000224000480000009001000000000000000000000000000000000000000000000000000000000000000000000000000000001b6000c48c48c4800000000000000000000000002a0094949400000000000000000000580a28a00000000000000000050294a0000000000000000000000000000000000000a0249240000849000000000000000000000030c46240000000000000449280000000000000a51400000000000000294a0000000000000000000000000044920009200000000000000024c4800000000000492800000004a000000025000000000000000000009240048000000000000000000000000000000000000000000000000000000000028092400042400000224009000024020000000000000000000000000000000000000000000000000000000000000000000fc030303000000000001c222000000000000000000000000000000000000000000000000000000000000160a52800000000142aa8000000000189200000012a000000000000000000000000000000019860000002900000000000000000000000000000000000000000002a9400000005550000000a400000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c4800000024940000025000004a000000000049201200000000189000001280001400014000000048200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f80000000000038000000000000000000000003800000006000000000000000018000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330c00000a4000000000000000000000005528000055500000520005400000000000000004c00002400000000000000002a002a0001200140000000000006000400000000000050050040400000000514500514500514500514500000000000000000004904904904900000000000000000000000000000450450450450000000000242424240000000000000000000050505050000000088880000000000000000000000000000000000028028a00a28a00000000041209200000000000000088228228000000121212000000000000000414140000088800000000000000000000000011005145000000048248000000000001045000084800000000505000011000000000000000000000a28a0000004900000000008a000240000002800800000000000000000000000000000000000000000000000000000000000000000000000000000000001b61b61b61b60000000000000000000000000002a2a2a2a0000000000000000000001659658000000000000000000294a50000000000000000000000000000000000000028a28a00001248000000000000000000000061b0db000000000000011454000000000000052cb0000000000000014a5000000000000000000000000001145000490000000000000000a1b60000000000014540000000258000000128000000000000000000028a0024000000000000000000000000000000000000000000000000000000000000a28a0000920000008a00480000a01000000000000000000000000000000000000000000000000000000000000000000000fcfcfcfc00000000001dddc0000000000000000000000000000000000000000000000000000000000000b5ad600000000015554000000000036d80000005500000000000000000000000000000000679f8000016e000000000000000000000000000000000000000000156b00000002aa80000005b0000054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1b60000000a2a0000012c000025000000000014500900000000036c00000540000b0000a00000001410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffff80000007ff80000000000000000000007ff800001fe0000000000000007f800f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf3f00005b800000000000000000000002ad600002aa800002d8002a000000000000000033f0001b80000000000000001580150000d800a0000000000001f8038000000000002c028030200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffe00007ff800000000000007ff8001fe0000000007f80f00000000000000000000000000000000000000000007ff803f00000000000ff000fc0000001f03800000000000000000000000000000003fc03e00000781c000003c3000000000000000000000003f07000070c0032000000000000000000000000000001b61b61b61b600000000000000000015151515000000000000000000000000000000001c71c700000000000051451400000000000000000000018c6300000009240000000000000000000000000000000000000000000036db600000000002aa80000000000000000000dce00000000028a2800000000000000059800000920000000000000000000000000000001fe000000000aa80000000000001e00000a800000000019800014000000000000000000000003f0000001c00000000003800060000000c00800000000000000000000000000000000000000000000000014514014514014514014514000000000000000000000000000000000000000000000000000000000000001501501501500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a28a28a0000000000000000000000000000000000a2a0a80000000000000000000000000000000000000000000000000000000000000000001555400000000000000000000000000015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001231231230006d800000000000000029292900540000000000000000000000000000000c30c070000000000092490140000000000000000000018c60600000124200000000000000000000000000000000000000000000248036c00000000540a80000000000000000008c0e00000000492028000000000000009830000121000000000000000000000000000000006d8000000140a80000000000007000010a0000000001830002200000000000000000000000036c00000a80000000001c00050000000c01000000000000000000000000000000000000000000000000086101486101486101400000051450000000000000000000000000000000000000000000000000000ccc00814814814000540000000000000000000000000000000049000000000000000000000000000000000000000000db000002a000010c3080000a28a000000000000000000000000001c043028002a0000000000000000000000004800000000000000000000000000007000050000a0005145000000000000000000000180805400000000000020000000000000000000000c0010000000000000000000000000000000000000000000000000000000000000000db0000a8000000e00280000c040000000000000000000000000000000000000000000000000004804804800000000000000000a0a0a0000000000000000000000000000000000000000000000000000000000002828280000000000000000000000000028a280000000000000000000000000000000000000002480000000001500000000000000000000000000000000000000000022800000000000000000001500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145140000000000000000001500000000000000000000000000000a28a0000000000000a80000000000000000000000000000000000000000000000000024024000918918000000000000000141401494800000000000000000000000000000010401860000000000145012480000000000000000000021018c00000484800000000000000000000000000000000000000000000009048c000000000a290000000000000000000030c00000000a02490000000000000000c60000424000000000000000000000000000000009180000000a290000000000000600002240000000000c60004800000000000000000000000048c0000290000000000180012000000180400000000000000000000000000000000000000000000000014043094043080000043080a43080a000000000000000000000000000000000000000000000000001986611091080040a40a00000000000000000000000000000001b12000000000000000000000000000000000000000012360000a5000028002184086101400000000000000000000000001b0a002052050000000000000000000000018900000000000000000000000000006c0012800044043080a00000000000000000000361040a000000000000a0000000000000000000001b005000000000000000000000000000000000000000000000000000000000000000123000290000000c0090000181000000000000000000000000000000000000000000000000000c09c09000240240000000000085850050500000000000000000000000000000000000000000000000000000000a1a100141400000000000000000000f0218405140000000000003000000000000000000000006009048000001028a00000000000000000000000000000000000000060050500000000000000181028a0000000008000000000000000000000000000000000000000000000000000000000000000000000000000000510c2028000000000000006c90280000000028000000000003602808610140000000000c814000000400000000c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004848000000000000052800000000000000000000000110000000aa00000000000000000900000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004824000000514000000000000000000000028280000000000000a280000000000000000000048000145000000000000000001400000028a00000000000000048000a0000000000002800002800000000000000000000000000000000000000002402402400000000000000000001414140000000000000000000000000000000001041000000000000014514000000000000000000000008420000001240000000000000000000000000000000000000000000000020120000000000828000000000000000000008200000000028a2800000000000000021000009200000000000000000000000000000000024000000008280000000000001000008a000000000021000240000000000000000000000000120000028000000000040005000000040200000000000000000000000000000000000000000000000000514500000014043094043094043080000000000000000000000000000000000000000000000000001998450001109109108000000000000000000000000000000006d8000000000000000000000000000000000000000004900000a800000a00a021280861000000000000000000000000004c02208848840000000000000000000000036c0000000000000000000000000001200054000104140430800000000000000000000984110800000000000580000000000000000000004802800000000000000000000000000000000000000000000000000000000000000004800028000000200280000408000000000000000000000000000000000000000000000000001b6000c09c09c0900000000002a0085858500000000000000000000000000000000000000000000000000000004a00a1a1a1000000000000000000000fca0218610000000000000e00000000000000000000000c303812000004430a000000000000000000000000000000000000000a28684000000000000007e44308000000007000000000000000000000000000000000000000000000000000000000000000000000000000000245010c20000000000000013444200000000160000000000009014028086100000000003221000000300000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b0004848480000001a014a500000000000000000000e0111000140aaa000000000000030248010a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001981c09000028614000000000000000000015434200000000001fd0c2000000700000000000098120021850000000000000002a1000003c30800006000000001812010a00000000001420001c200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000484848000000294a000000000000002220002aa8000000000920054000000000000000000000000000000000000000002120002500000000000440155400000004815000000000000000000000000000000009002500000020a80000090500000000000000000000000900a0000214001100000000514500514500514500514500000000000000000000000000000000000000000000000000000000000450450450450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028028a00a28a00000000000000000000000000000088228228000000000000000000000000000000000000000000000000000000000000000011005145000000000000000000000001045000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b61b61b61b60000000000002a2a2a2a0000000000000000000000000000000000000000000000000000000004a4a4a4a00000000000000000000000028a28a0000000000000000000000000000000000000186c36c00000114540000000000000000000000000000000000000004929280000000000000000114500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0145140000000000000000211400000000000000000000000000000a28a0000000000008a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b7b7b7b000000000d6b5a000000000000000000000eeee000015554000000000000006db000550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006361b60000128a800000000000000000000a949400000000000025140000000000000000000636c000a2a00000000000000014a00000014500000000000000036c00540000000000094000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffb7b7b0000007d6b40000000000000fddc001d55000000000f6c01a80000000000000000000000000000000000000000fdec001da0000000000fb802aa80000003b02a0000000000000000000000000000003f600da000003c1500000360a0000000000000000000000f60340001c28006200000000000000000000000000000000000000000000000000000000000000000000007e7e7e7e00777700000000000000000000000000000000000000000739ce036d800000000000000000000000006666055000000000000000000000000000000000000000000000000000000000fff00fc00000000000000000000000000000dce036c000000000000000002cc0a80000000000000000000000000000000000000000ff00f8000000000000003c1c00000000000006605000000000000000000000000000000fc03800000000001c1800000030800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d86d86d86d8000545454540000000000000000000000000000000000000001616161600145145000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036db6000aaa00000000000000000000000028b0b000a28a000000000000000000000000000000000000000000000000000000000000056d8002aa00000000000000015802a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018618018618018618018618000000049049049049000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c30c30c000000924900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0c0c03f044438000000000000000000000000000000000000000063183849180000000000000000000000000ccc3152000000000000000000000000000000000000000000000000000000000007e01c00000000000000000000000000001183848c00000000000000000986290000000000000000000000000000000000000000007e038000000000000001c180000000000000c3120000000000000000000000000000001f83800000000001c30000000620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000481c81c8180036c50d0d0802a0000000000000000000000000000000000000107070600b10c3080a0000000000000000000000000000000000000000000000000000000000007e1c0000000000000000000000248006d8a8054000000000000000000000021830058861014000000000000000000000000000000000000000003860000000000000005001b62805400000000000001016205000000000000000000000000000000610000000000000000000000000000000000000000000000000000000000000000000007e700000000730000064000030c00330c00330c0030000000c30c048148148100024800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001998012400000000000000000000db01500000618600000186180920012400000000000000000000000000000000000000000000000000000000000000000009801200000000000001602800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d80a80000000000016050000000000000000000000000000006d85400000001614000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060060060000000820800000000000000000000000000000006060600001084000000000000000000061860004900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186180004900000000000000000000000000000000000000000000000000000000000000000030c300024800000000000000000000000000000000000000000001861804900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0c0004400000000000000000000000000000000000000000000c600240000000000000000000000000000cc0500000000000000000000000000000000000000000000000000000000000018020000000000000000000000000000000c601200000000000000000019828000000000000000000000000000000000000000000180400000000000000030400000000000000cc50000000000000000000000000000000060400000000000308000000190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012012000481c8185050050d0800000000000000000000000000000000000004848010706514043080000000000000000000000000000000000000000000000000000000000001e3000000000000000000000000120903028a100000000000000000000000a00838328086100000000000000000000000000000000000000000079800000000000000048240c28a100000000000000420c884000000000000000000000000000001ec00000000000000000000000000000000000000000000000000000000000000000000018800000000c800001a0000c0030cc0030c00000030c00330c003812812000481481000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066019ec090000000000000000001206e85000180001860061800700482408000000000000000000000000000000000000000000000000000000000000000003019e0480000000000020dc28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006903d4200000000000a0e840000000000000000003f000000000903a1000000020e1000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000198198000006006514002080000000000000000000000000009898000606a5002100000000000000001860018690240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006606180062890200000000000000000000000000000000000000000000661200000000006ca0050c3000d4481000000000000000000000000000000310000000da80618006902000000000000000000000320001a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006006000820000000000000000000000003030021000000000000001860900000000000000000000000000000000000000000000c010000000000000c0c021000000000030c240000000000000000000000000000000180400000000060400000c32400000000000000000000000c10000000c20000c800000000000000000000000000000000000000000000000000000120120120000050505000000000000000000000000000000000000000000484848000514500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040240020a00000000000000000000000024242400a28a000000000000000000000000000000000000000000000000000000000000010090020a0000000000000010902280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c30000000c0030cc0030cc0030c12400081281281200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066601b6000000000000000000004902a0000060060019800618208140900000000000000000000000000000000000000000000000000000000000000000006660db0000000000000921500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010242140000000000049128000000000000000000000000000000240a0000000090a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e60000198198199a0051450000000000000000000000000001600098989940294a0000000000000000600186190248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019807800619430240000000000000000000000000000000000000000000799ec00000000019340087000c321812000000000000000000000000000001ce00000012501800619024000000000000000000000cc00024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000661981980a514000000000000000000000134c4c154a000000000000066185200000000000000000000000000000000000000000c3304a000000000015313154a0000000004c3148000000000000000000000000000008661280000000298a8000030c48000000000000000000000330a0000013140003100000000018618018618018618018618000092092092092000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00c30030c3002090490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f30f30f30f30034d34d000000000000000000000000000000b0b0b0b005294a000000000000000000c30c3012480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030cc030c304a1240000000000000000000000000000000000000000000000000000000000000001406186050920000000000000000000000000000000000000000000030c3012400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffccf30f30fad34000000000000000000000f65858754a0000000000003cc30d20000000000000000000000000000000000000001f9e61da000000000015616154a00000000058614800000000000000000000000000001bcc36800000002b0a8000061848000000000000000000001e61a0000016140006100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff03ffc7ff8ff3fcf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff81f8ff1f9f380000000000000000000000000000000000000000000000000000000000000000000ff03e3c73cc0000000000000000000000000000000000000000000000fc0e38cc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f9f9f9f801ce7381dddc1b6c199982a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019e7e0099c0ddc1b6133054000000000000000000000000000000000000000000000000000000000000000019f8019c0b82c198280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f03f03f03f0001c71c7001c1c1c1c0030c30c018c6301248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060781f800118e0060e0e001861804630124000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e00007e00007e00007e00000000e00e00e00e00000e00e00e00e000060606060006060606002222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc003800700c030800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0700e060c4000000000000000000000000000000000000000000000000000000000000000000000fc1c38c32000000000000000000000000000000000000000000000003f1c73340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000606060001fe31801e2201e481e6601d42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260007f600f201e40ec03a100000000000000000000000000000000000000000000000000000000000000006001fe00f03c1e01c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000003c03c03c000003f6186001ce0e0e0001cc30c003631801a481000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000187800001fa60039870000e6180069801a408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8739864000000000000000000000000000000000003f3bb340000001f80001f80001f8000000000007e07007007000000e07007007000000e1818180006181818000644402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0380070030182000000000000000000000000000000000000000000000000000000fc0e03818184000000000000000000000000000000000007e3838632000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8000000e00000038000180001802000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0001c00000e000180018040000000000000000000000000000000000000000000000000001f8000e001c0180060400000000000000000000000000000000000fc01c01c0c0c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060600000c6000220012000660140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018180063002200900cc0a000000000000000000000000000000000000000000000000000000000000000006060063044120661400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00c000003c03c082001863030000e0e30c0030c8400c6481200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060001e01e04030c6000707180061900c6409000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e078c679800000000000000000000000000000000000c0c44c8000007e00007e000000000001f80001f803803800000700703803800000700706060001818606000181888044000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e7806c07380cc36140000000000000000000000000000000000000000000000000000cf01b09c2636280000000000000000000000000000000000780c1c18c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8007e00000e070000381c00186001860240000000000000000000000000000000000000000000000000000000000000000000000000003c003f000c0e000e07001860186048000000000000000000000000000000000000000000000018007e00607040e0860618480000000000000000000000000000000003f000e00e0303080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006006006000004104000018181800018618001084009200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c03003000420800c0c0c0030c3010840490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc000000000003f00003f00003f000e000001c01c01c0e000001c01c01c0c000303030c0003030308044400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0c00c83c6079864340000000000000000000000000000000000000000000000000000980120b02c24280000000000000000000000000000000000c00830308400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f03f000fc0000e381c0038e0700330c0330c0a4000000000000000000000000000000000000000000000000000000000000000000000000061e007e000983806381c0330c130c1480000000000000000000000000000000000000000000000300fc000c1c043808c0c3048000000000000000000000000000000007e00038038060608000000000000000000000000003f00003f00003f00003f00000003803803803800003803803803800030303030003030303002222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff03f000fc0000fc703803f1c0e00f30c0f30c0d2000000000000000000000000000000000000000000000000000000000000000000000000067807e000058700670380330c0b0c0a4000000000000000000000000000000000000000000000030fc0000c38027004c0c302400000000000000000000000000000007e00007007006060400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc0fff1ffe3fc0ff1e3ffc7e7f9f8f9cff3ef73d81f8e399a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc03ffc001ffe007f807f83c03ffc3f01fe07e1f1c003fc01f03c1c03c300fc1c38c3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff00003ffc0000fff000ff000ff03c0000003ffc000fc00000ff00003f0007c01c0001fe003e003c01c00f03000fc0e01c0c18800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000fff000000000000fff00000000ff00000000ff0000f000000000000fff000000fc00000003fc000003f00000f800700000000ff00000f8000780070000f00c000003f000e001c0300c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc000003f000e001c03f00e1c003818060706300c108c27e071c6640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffc000000fc0003fe0001f801f801c0fc001c03e00780e0603fc003e03c0e03c0c3f00e1c30c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffff000000007fc00001ff00003f0003f001c00003ffc00003f00000ff00000fc000f800e001fe0007c003c00e00f00c03f00700e03061000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000fff000000000000fff000000000ff00000000ff00000f0000000000fff00000003f00000003fc000000fc00001f00038000000ff000001f0000780038000f00300000fc0007000e00c030400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000180001e00000f000300030180001006000c008041e0001e0060181e018600181021840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe00000000000fc000003f000001e0001e00030007fe0000003e00007f800001f8000f8003803f00003c001e00380780181e000c038060c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffff8000000000000000007ff8000000000007ff80000000007f800000007f8000007800000007ff8000000007e0000001fe0000001f800001f0000e000007f8000001f00003c000e000780060001f80001c003801806040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f80000000000001c000000700000018000180001007e00000000700007e000001f80001c0007007000003000380070060018180004030060408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffe000000000000000000001ffe000000000001ffe00000000001fe00000001fe0000001e000001ffe00000000007e0000007f80000001f800000f80001c0001fe0000000f80000f0001c001e0006001f800003800700180602000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffff8000000000000000000000007ff8000000000007ff8000000000007f800000007f80000000780007ff8000000000007e000001fe00000001f8000007c000038007f800000007c00003c000380078000601f8000007000e0018060100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x490aa0100804020100804020191b5e44530080402010080403216a481a71f2800402010080610cf8f33a3acd8e130020100804971b644698f19634608e018bb062c450080402010080403155f4517b1321004020100805f4b9892e222b7880f80201008047b0f59439630d58430720100804023885aae14aa84aa6110752419470519004020100805d89f8227a069d810b80201008045b014c4012eff4b3f852010080402287ea45f8907da3df401008040201123e516f8453ddbe857b211ea837a0780201008043af33f3c8faf13e3c03201008040218779dddc76769d5d8010080402010a3ace2ea383a4020100804020100845d06d738041ee634394cee43338c160100804020a71185c2607017dbe0100804020103378b6dd2d37002010080402010080db6576d00402010080402010080400d900804020100954020100805b0010080402d72980402016b354020100b51a65000805a4d16800402cf6733498016632d94c90092d90c76311c02c262b1186c200804020160914020100b017e01008057cbd2100402bc5dae802015cae16e3e00ad96ab4598047ab258ac0720157ab95aac008e156aa5480402a55429d4ca50080402a4518c8020151285400100a7d3c9d17005389b4d264022d4c25d2c2900a5528934900450914823c020147235180100891168a00804028644a210e86008050a8441878028240a00fe010e9f8fa7c0c804f67a3c9e002183b9d8ea01009d0e672008042871380040201379b8020100844da01008040269361acd4690083cd0673302c02653218cc40105184c05f00804bc5d2e00402062d968020100964b0010080406570080402012b00402010080002010080402550080402012a14c020100948a250008049e4e26930024b2512490472311402010091086420080482401f8f8023d1e0ec7439008e06e361a8d06632008046230178b8022d160ac5429008a04e261280402241188842200f878021d0e06c3419008602e160a804021409848020100844200f07034180b0082812080380402060281002010080c0401008040200,bitsTable⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem rows5 : tab5.checkRows = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem masks5 : tab5.checkMasks = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem sound5 : tab5.Sound := ⟨rows5,masks5⟩
def i5_0 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179]
def t5_0 : List (List Nat) := [[84,31,27],[85,49,28],[89,66,58],[100,69,40],[119,107,75],[122,110,76]]
def q5_0 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_0 : Verified tab5 i5_0 t5_0 q5_0 := ⟨by decide +kernel,by decide +kernel⟩
def i5_1 : List Nat := [1898,1897,1896,1895,1894,1893,1892,1891,1890,1889,1888,1887,1886,1885,1884,1883,1882,1881,1880,1879,1878,1877,1876,1875,1874,1873,1872,1871,1870,1869,1868,1867,1866,1865,1864,1863,1862,1861,1860,1859,1858,1857,1856,1855,1854,1853,1852,1851,1850,1849,1848,1847,1846,1845,1844,1843,1842,1841,1840,1839,1838,1837,1836,1835,1834,1833,1832,1831,1830,1829,1828,1827,1826,1825,1824,1823,1822,1821,1820,1819,1818,1817,1816,1815,1814,1813,1812,1811,1810,1809,1808,1807,1806,1805,1804,1803,1802,1801,1800,1799,1798,1797,1796,1795,1794,1793,1792,1791,1790,1789,1788,1787,1786,1785,1784,1783,1782,1781,1780,1779,1778,1777,1776,1775,1774,1773,1772,1771,1770,1769,1768,1767,1766,1765,1764,1763,1762,1761,1760,1759,1758,1757,1756,1755,1754,1753,1752,1751,1750,1749,1748,1747,1746,1745,1744,1743,1742,1741,1740,1739,1738,1737,1736,1735,1734,1733,1732,1731,1730,1729,1728,1727,1726,1725,1724,1723,1722,1721,1720,1719]
def t5_1 : List (List Nat) := [[1774,1714,1552],[1771,1711,1551],[1762,817,543],[1762,1043,665],[1762,1287,665],[1762,1287,818],[1762,1287,1103],[1762,1539,1043],[1762,1702,544],[1762,1702,666],[1762,1702,1540],[1759,1288,666],[1759,1288,1105],[1759,1454,1034],[1759,1699,540],[1759,1699,665],[1759,1699,1539],[1750,818,545],[1750,1283,817],[1750,1283,1102],[1750,1527,1042],[1750,1690,546],[1750,1690,1528],[1747,605,540],[1747,1284,606],[1747,1284,1107],[1747,1528,1032],[1747,1687,539],[1747,1687,1527],[1738,1279,938],[1738,1279,1104],[1738,1332,1034],[1738,1678,545],[1738,1678,939],[1738,1678,1516],[1735,606,544],[1735,1031,939],[1735,1280,605],[1735,1280,939],[1735,1280,1106],[1735,1516,1031],[1735,1675,543],[1735,1675,938],[1735,1675,1515],[1726,1666,1504],[1723,1663,1503]]
def q5_1 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_1 : Verified tab5 i5_1 t5_1 q5_1 := ⟨by decide +kernel,by decide +kernel⟩
def i5_2 : List Nat := [1718,1717,1716,1715,1714,1713,1712,1711,1710,1709,1708,1707,1706,1705,1704,1703,1702,1701,1700,1699,1698,1697,1696,1695,1694,1693,1692,1691,1690,1689,1688,1687,1686,1685,1684,1683,1682,1681,1680,1679,1678,1677,1676,1675,1674,1673,1672,1671,1670,1669,1668,1667,1666,1665,1664,1663,1662,1661,1660,1659,1658,1657,1656,1655,1654,1653,1652,1651,1650,1649,1648,1647,1646,1645,1644,1643,1642,1641,1640,1639,1638,1637,1636,1635,1634,1633,1632,1631,1630,1629,1628,1627,1626,1625,1624,1623,1622,1621,1620,1619,1618,1617,1616,1615,1614,1613,1612,1611,1610,1609,1608,1607,1606,1605,1604,1603,1602,1601,1600,1599,1598,1597,1596,1595,1594,1593,1592,1591,1590,1589,1588,1587,1586,1585,1584,1583,1582,1581,1580,1579,1578,1577,1576,1575,1574,1573,1572,1571,1570,1569,1568,1567,1566,1565,1564,1563,1562,1561,1560,1559,1558,1557,1556,1555,1554,1553,1552,1551,1550,1549,1548,1547,1546,1545,1544,1543,1542,1541,1540,1539]
def t5_2 : List (List Nat) := [[1703,1544,1125],[1702,1073,666],[1702,1491,1074],[1702,1540,1073],[1702,1540,1107],[1699,1488,1103],[1699,1539,1106],[1691,1532,1123],[1690,924,546],[1690,1485,1073],[1690,1485,1107],[1690,1528,1105],[1687,630,539],[1687,1482,1061],[1687,1482,1102],[1687,1527,1104],[1686,1525,1098],[1678,1479,1106],[1678,1516,1103],[1675,1061,938],[1675,1476,1060],[1675,1515,1061],[1675,1515,1102],[1674,1513,1096],[1656,1497,1356],[1648,532,269],[1648,532,476],[1648,640,363],[1648,779,514],[1648,1073,318],[1648,1073,608],[1648,1073,666],[1648,1288,532],[1648,1288,544],[1648,1288,640],[1648,1288,666],[1648,1288,1073],[1648,1288,1105],[1648,1454,951],[1648,1454,1034],[1648,1454,1073],[1648,1491,1074],[1648,1491,1348],[1648,1540,1073],[1648,1540,1107],[1647,1457,529],[1647,1457,939],[1647,1457,1043],[1647,1457,1064],[1647,1489,1065],[1646,1455,1035],[1640,533,271],[1640,780,516],[1640,924,546],[1640,924,818],[1640,1284,533],[1640,1284,546],[1640,1284,924],[1640,1284,943],[1640,1284,1074],[1640,1284,1107],[1640,1340,1073],[1640,1446,950],[1640,1446,1033],[1640,1485,1034],[1640,1485,1073],[1640,1485,1107],[1640,1485,1340],[1640,1528,1105],[1639,1449,938],[1639,1449,1042],[1639,1483,1043],[1639,1483,1064],[1632,1280,939],[1632,1479,1035],[1632,1479,1332],[1631,1477,1063],[1624,1473,1324],[1613,1494,1462],[1606,1489,1065],[1605,1287,665],[1605,1488,1033],[1605,1488,1454],[1598,1338,666],[1598,1338,1032],[1598,1483,1031],[1598,1483,1064],[1597,314,265],[1597,526,511],[1597,630,539],[1597,630,605],[1597,1283,526],[1597,1283,539],[1597,1283,630],[1597,1283,663],[1597,1283,1060],[1597,1283,1102],[1597,1340,660],[1597,1340,1035],[1597,1446,1061],[1597,1482,1034],[1597,1482,1061],[1597,1482,1102],[1597,1482,1446],[1597,1527,1104],[1591,1331,1033],[1590,1330,529],[1590,1330,665],[1590,1330,1031],[1590,1330,1064],[1590,1477,1063],[1589,315,269],[1589,528,466],[1589,528,514],[1589,915,885],[1589,1061,775],[1589,1061,810],[1589,1061,938],[1589,1279,528],[1589,1279,543],[1589,1279,915],[1589,1279,938],[1589,1279,1061],[1589,1279,1104],[1589,1332,659],[1589,1332,1034],[1589,1332,1061],[1589,1476,1060],[1589,1476,1438],[1589,1515,1061],[1589,1515,1102],[1581,1470,1430],[1577,1397,1292],[1576,1315,1291],[1573,495,246],[1573,495,445],[1573,577,318],[1573,817,543],[1573,996,317],[1573,996,363],[1573,996,665],[1573,1287,665],[1573,1287,818],[1573,1287,996],[1573,1288,997],[1573,1348,996],[1573,1392,269],[1573,1392,363],[1573,1392,997],[1573,1392,1288],[1573,1539,996],[1573,1539,1106],[1572,633,608],[1572,1064,1034],[1572,1287,633],[1572,1288,666],[1572,1310,539],[1572,1310,608],[1572,1310,633],[1572,1310,1034],[1572,1310,1102],[1572,1310,1287],[1572,1454,1034],[1572,1454,1064],[1572,1540,1107],[1569,496,248],[1569,818,545],[1569,850,780],[1569,1283,817],[1569,1340,997],[1569,1387,271],[1569,1387,545],[1569,1387,818],[1569,1387,996],[1569,1387,1106],[1569,1387,1284],[1569,1527,1104],[1568,252,242],[1568,329,314],[1568,605,540],[1568,1284,606],[1568,1305,511],[1568,1305,540],[1568,1305,605],[1568,1305,1009],[1568,1305,1103],[1568,1305,1283],[1568,1446,1008],[1568,1528,1105],[1565,918,810],[1565,1064,1034],[1565,1279,938],[1565,1280,918],[1565,1332,1034],[1565,1332,1064],[1565,1382,546],[1565,1382,810],[1565,1382,918],[1565,1382,1034],[1565,1382,1107],[1565,1382,1280],[1565,1515,1102],[1564,254,213],[1564,254,245],[1564,606,544],[1564,790,775],[1564,1009,776],[1564,1009,885],[1564,1009,939],[1564,1279,1008],[1564,1280,605],[1564,1280,939],[1564,1280,1009],[1564,1300,514],[1564,1300,885],[1564,1300,1008],[1564,1300,1279],[1564,1438,1009],[1564,1516,1009],[1564,1516,1103],[1561,1377,1276],[1560,1295,1275],[1540,1079,1049],[1539,1073,1043]]
def q5_2 : List (List Nat) := [[1648,1288,1073,666],[1640,1284,924,546],[1640,1485,1340,1073],[1597,1283,630,539],[1597,1482,1446,1061],[1589,1279,1061,938],[1573,1287,996,665],[1573,1392,1288,997],[1572,1310,633,608],[1572,1310,1287,633],[1572,1454,1064,1034],[1569,1387,818,545],[1568,1305,605,540],[1565,1332,1064,1034],[1565,1382,918,810],[1565,1382,1280,918],[1564,1280,1009,939],[1564,1300,1279,1008]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_2 : Verified tab5 i5_2 t5_2 q5_2 := ⟨by decide +kernel,by decide +kernel⟩
def i5_3 : List Nat := [1538,1537,1536,1535,1534,1533,1532,1531,1530,1529,1528,1527,1526,1525,1524,1523,1522,1521,1520,1519,1518,1517,1516,1515,1514,1513,1512,1511,1510,1509,1508,1507,1506,1505,1504,1503,1502,1501,1500,1499,1498,1497,1496,1495,1494,1493,1492,1491,1490,1489,1488,1487,1486,1485,1484,1483,1482,1481,1480,1479,1478,1477,1476,1475,1474,1473,1472,1471,1470,1469,1468,1467,1466,1465,1464,1463,1462,1461,1460,1459,1458,1457,1456,1455,1454,1453,1452,1451,1450,1449,1448,1447,1446,1445,1444,1443,1442,1441,1440,1439,1438,1437,1436,1435,1434,1433,1432,1431,1430,1429,1428,1427,1426,1425,1424,1423,1422,1421,1420,1419,1418,1417,1416,1415,1414,1413,1412,1411,1410,1409,1408,1407,1406,1405,1404,1403,1402,1401,1400,1399,1398,1397,1396,1395,1394,1393,1392,1391,1390,1389,1388,1387,1386,1385,1384,1383,1382,1381,1380,1379,1378,1377,1376,1375,1374,1373,1372,1371,1370,1369,1368,1367,1366,1365,1364,1363,1362,1361,1360,1359]
def t5_3 : List (List Nat) := [[1516,1061,1031],[1515,1058,1028],[1491,1348,1021],[1490,1042,663],[1490,1346,664],[1490,1457,939],[1490,1457,1043],[1488,1454,951],[1488,1454,1034],[1485,1040,659],[1485,1073,1043],[1485,1340,660],[1485,1340,1015],[1485,1340,1035],[1485,1340,1073],[1484,315,269],[1484,606,544],[1484,779,514],[1484,817,543],[1484,818,605],[1484,1031,939],[1484,1043,665],[1484,1070,200],[1484,1070,269],[1484,1070,315],[1484,1070,514],[1484,1070,543],[1484,1070,544],[1484,1070,605],[1484,1070,779],[1484,1070,818],[1484,1070,1040],[1484,1338,544],[1484,1338,666],[1484,1338,1032],[1484,1338,1070],[1484,1338,1105],[1484,1449,543],[1484,1449,938],[1484,1449,1042],[1484,1449,1070],[1484,1449,1104],[1483,1064,1034],[1482,1040,951],[1482,1061,1031],[1482,1446,950],[1482,1446,994],[1482,1446,1033],[1482,1446,1061],[1479,1332,659],[1479,1332,1034],[1478,1032,943],[1478,1330,665],[1478,1330,1031],[1478,1441,942],[1476,1438,986],[1460,1050,678],[1459,924,546],[1459,1049,640],[1459,1049,666],[1457,929,545],[1457,1043,633],[1457,1043,665],[1457,1073,665],[1457,1073,1043],[1454,1064,1034],[1449,1042,663],[1449,1061,938],[1449,1070,543],[1448,1039,657],[1446,979,950],[1446,1070,950],[1422,780,516],[1422,824,533],[1422,824,546],[1422,924,217],[1422,924,546],[1422,924,818],[1422,1021,608],[1422,1021,640],[1422,1021,666],[1421,1020,617],[1421,1020,634],[1420,784,517],[1420,929,215],[1420,929,824],[1420,1017,609],[1392,800,530],[1392,982,363],[1392,997,361],[1392,997,634],[1392,1288,824],[1392,1288,982],[1392,1288,997],[1392,1310,997],[1387,254,213],[1387,315,269],[1387,605,529],[1387,818,529],[1387,818,545],[1387,818,605],[1387,979,269],[1387,979,315],[1387,979,329],[1387,979,529],[1387,979,605],[1387,979,818],[1387,996,363],[1387,996,633],[1387,996,665],[1387,1008,916],[1387,1064,1034],[1387,1284,546],[1387,1284,606],[1387,1284,979],[1387,1284,1107],[1387,1305,529],[1387,1305,605],[1387,1305,818],[1387,1305,979],[1387,1305,996],[1387,1305,1009],[1387,1305,1034],[1387,1305,1064],[1386,528,514],[1386,779,514],[1386,779,528],[1386,817,543],[1386,817,630],[1386,915,885],[1386,994,199],[1386,994,215],[1386,994,514],[1386,994,543],[1386,994,630],[1386,994,817],[1386,1061,938],[1384,921,893],[1382,918,810],[1382,1009,810],[1382,1009,918],[1382,1280,545],[1382,1280,605],[1382,1280,918],[1382,1280,1009],[1382,1280,1106],[1382,1300,1008],[1381,917,888],[1370,784,496],[1370,818,545],[1370,850,201],[1370,850,780],[1370,982,577],[1370,982,665],[1369,255,215],[1369,633,608],[1369,779,514],[1369,780,516],[1369,818,529],[1369,824,546],[1369,855,200],[1369,855,248],[1369,855,516],[1369,855,784],[1369,980,318],[1369,980,332],[1369,980,608],[1369,980,666],[1369,1064,1034],[1369,1269,514],[1369,1269,516],[1369,1269,529],[1369,1269,608],[1369,1269,779],[1369,1269,800],[1369,1269,818],[1369,1269,855],[1369,1269,938],[1369,1269,980],[1369,1269,1034],[1369,1269,1064],[1366,204,199],[1366,301,200],[1366,584,514],[1366,779,514],[1366,779,584],[1366,780,516],[1366,780,585],[1366,1266,514],[1366,1266,516],[1366,1266,585],[1366,1266,780],[1366,1266,885],[1366,1266,939],[1363,585,441],[1363,1263,584],[1363,1263,888]]
def q5_3 : List (List Nat) := [[1484,1070,315,269],[1484,1070,779,514],[1484,1070,818,605],[1484,1338,1070,544],[1484,1449,1070,543],[1457,1073,1043,665],[1387,818,605,529],[1387,979,315,269],[1387,979,605,529],[1387,979,818,529],[1387,979,818,605],[1387,1305,605,529],[1387,1305,818,529],[1387,1305,818,605],[1387,1305,979,529],[1387,1305,979,605],[1387,1305,979,818],[1387,1305,1064,1034],[1386,779,528,514],[1386,994,817,543],[1386,994,817,630],[1382,1009,918,810],[1382,1280,1009,918],[1369,1269,779,514],[1369,1269,818,529],[1369,1269,855,516],[1369,1269,980,608],[1369,1269,1064,1034],[1366,779,584,514],[1366,1266,780,516],[1366,1266,780,585]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_3 : Verified tab5 i5_3 t5_3 q5_3 := ⟨by decide +kernel,by decide +kernel⟩
def i5_4 : List Nat := [1358,1357,1356,1355,1354,1353,1352,1351,1350,1349,1348,1347,1346,1345,1344,1343,1342,1341,1340,1339,1338,1337,1336,1335,1334,1333,1332,1331,1330,1329,1328,1327,1326,1325,1324,1323,1322,1321,1320,1319,1318,1317,1316,1315,1314,1313,1312,1311,1310,1309,1308,1307,1306,1305,1304,1303,1302,1301,1300,1299,1298,1297,1296,1295,1294,1293,1292,1291,1290,1289,1288,1287,1286,1285,1284,1283,1282,1281,1280,1279,1278,1277,1276,1275,1274,1273,1272,1271,1270,1269,1268,1267,1266,1265,1264,1263,1262,1261,1260,1259,1258,1257,1256,1255,1254,1253,1252,1251,1250,1249,1248,1247,1246,1245,1244,1243,1242,1241,1240,1239,1238,1237,1236,1235,1234,1233,1232,1231,1230,1229,1228,1227,1226,1225,1224,1223,1222,1221,1220,1219,1218,1217,1216,1215,1214,1213,1212,1211,1210,1209,1208,1207,1206,1205,1204,1203,1202,1201,1200,1199,1198,1197,1196,1195,1194,1193,1192,1191,1190,1189,1188,1187,1186,1185,1184,1183,1182,1181,1180,1179]
def t5_4 : List (List Nat) := [[1341,1041,955],[1340,979,660],[1340,1070,660],[1338,1032,943],[1338,1070,544],[1338,1073,666],[1332,1064,1034],[1330,627,540],[1330,1031,918],[1330,1031,939],[1330,1061,939],[1330,1061,1031],[1328,630,539],[1328,1028,915],[1328,1028,938],[1327,1027,936],[1312,639,361],[1310,633,608],[1310,996,608],[1310,996,633],[1310,1287,540],[1310,1287,633],[1310,1287,818],[1310,1287,996],[1310,1287,1103],[1308,638,357],[1307,315,269],[1307,532,269],[1307,532,315],[1307,606,544],[1307,640,363],[1307,924,606],[1307,1015,201],[1307,1015,269],[1307,1015,441],[1307,1015,544],[1307,1015,606],[1307,1015,924],[1307,1073,666],[1305,495,445],[1305,605,529],[1305,605,540],[1305,779,514],[1305,818,529],[1305,818,605],[1305,979,514],[1305,979,529],[1305,979,605],[1305,979,779],[1305,979,818],[1305,979,850],[1305,997,634],[1305,1009,885],[1305,1009,918],[1305,1009,939],[1305,1064,1034],[1305,1283,539],[1305,1283,817],[1305,1283,979],[1305,1283,1102],[1300,567,527],[1300,975,885],[1300,1008,888],[1300,1008,916],[1300,1279,602],[1300,1279,975],[1300,1279,1008],[1289,826,552],[1288,824,533],[1288,824,546],[1288,929,546],[1288,929,824],[1288,980,666],[1288,1021,640],[1288,1021,666],[1288,1073,666],[1287,818,529],[1287,818,545],[1287,982,665],[1287,996,633],[1287,996,665],[1287,1079,665],[1285,615,550],[1284,606,544],[1284,924,546],[1284,924,606],[1284,1015,544],[1284,1015,606],[1284,1015,924],[1283,630,539],[1283,817,543],[1283,817,630],[1283,994,543],[1283,994,630],[1283,994,817],[1282,815,541],[1280,605,529],[1280,605,540],[1280,975,939],[1280,1009,918],[1280,1009,939],[1280,1058,939],[1279,602,526],[1279,602,539],[1279,627,539],[1279,627,602],[1279,976,938],[1279,986,915],[1279,986,938],[1279,1061,938],[1278,601,537],[1270,532,269],[1270,802,468],[1270,802,533],[1270,802,546],[1270,1073,318],[1270,1073,666],[1269,495,445],[1269,779,514],[1269,800,476],[1269,800,530],[1269,818,529],[1269,855,516],[1269,980,608],[1269,997,634],[1269,1064,1034],[1267,591,246],[1267,591,532],[1267,924,546],[1266,560,495],[1266,585,511],[1266,585,529],[1266,585,540],[1266,780,516],[1266,780,585],[1266,850,516],[1266,850,585],[1266,850,780],[1263,556,511],[1263,584,514],[1263,584,527],[1250,575,255],[1250,575,315],[1250,980,332],[1250,980,666],[1249,495,254],[1249,529,468],[1249,577,318],[1249,790,775],[1249,979,217],[1249,979,329],[1249,979,440],[1249,979,468],[1249,979,529],[1249,979,850],[1249,996,633],[1249,1009,918],[1247,795,492],[1247,795,779],[1247,976,845],[1247,976,938],[1236,529,468],[1236,577,332],[1236,759,441],[1236,759,496],[1236,996,363],[1236,996,633],[1235,757,445],[1235,757,493],[1234,450,440],[1234,495,301],[1234,496,248],[1234,560,201],[1234,560,269],[1234,560,301],[1234,560,495],[1234,585,441],[1234,585,529],[1234,850,201],[1234,850,206],[1234,850,441],[1234,850,450],[1234,850,517],[1234,850,585],[1234,918,810],[1234,997,361],[1234,997,634],[1233,455,444],[1233,557,492],[1233,557,539],[1233,779,557],[1233,818,557],[1207,311,264],[1207,627,441],[1207,627,602],[1207,988,809],[1206,987,808],[1206,987,916],[1205,314,265],[1205,602,526],[1205,602,539],[1205,630,440],[1205,630,539],[1205,630,605],[1205,986,810],[1205,986,915],[1205,986,938],[1194,732,215],[1194,1179,361],[1194,1179,733],[1191,314,265],[1191,315,269],[1191,389,201],[1191,706,200],[1191,732,314],[1191,733,269],[1191,733,315],[1191,1176,265],[1191,1176,269],[1191,1176,314],[1191,1176,363],[1191,1176,665],[1191,1176,732],[1188,314,265],[1188,315,269],[1188,326,200],[1188,326,242],[1188,326,265],[1188,326,311],[1188,492,441],[1188,602,539],[1188,605,529],[1188,918,810],[1188,976,775],[1188,976,810],[1188,976,845],[1188,976,938],[1188,1064,1034],[1188,1173,265],[1188,1173,269],[1188,1173,315],[1188,1173,326],[1188,1173,529],[1188,1173,567],[1188,1173,605],[1188,1173,666],[1188,1173,810],[1188,1173,976],[1188,1173,1034],[1188,1173,1064],[1187,311,252],[1187,329,199],[1187,329,314],[1187,605,540],[1187,975,790],[1187,975,939],[1179,720,271],[1179,733,269],[1179,733,530]]
def q5_4 : List (List Nat) := [[1330,1061,1031,939],[1310,996,633,608],[1310,1287,996,633],[1307,532,315,269],[1307,1015,606,544],[1307,1015,924,606],[1305,818,605,529],[1305,979,605,529],[1305,979,779,514],[1305,979,818,529],[1305,979,818,605],[1288,929,824,546],[1284,1015,606,544],[1284,1015,924,606],[1283,994,817,543],[1283,994,817,630],[1279,627,602,539],[1266,850,780,516],[1266,850,780,585],[1249,979,529,468],[1234,560,495,301],[1234,850,585,441],[1191,733,315,269],[1191,1176,314,265],[1191,1176,732,314],[1188,1173,315,269],[1188,1173,326,265],[1188,1173,605,529],[1188,1173,976,810],[1188,1173,1064,1034]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_4 : Verified tab5 i5_4 t5_4 q5_4 := ⟨by decide +kernel,by decide +kernel⟩
def i5_5 : List Nat := [1178,1177,1176,1175,1174,1173,1172,1171,1170,1169,1168,1167,1166,1165,1164,1163,1162,1161,1160,1159,1158,1157,1156,1155,1154,1153,1152,1151,1150,1149,1148,1147,1146,1145,1144,1143,1142,1141,1140,1139,1138,1137,1136,1135,1134,1133,1132,1131,1130,1129,1128,1127,1126,1125,1124,1123,1122,1121,1120,1119,1118,1117,1116,1115,1114,1113,1112,1111,1110,1109,1108,1107,1106,1105,1104,1103,1102,1101,1100,1099,1098,1097,1096,1095,1094,1093,1092,1091,1090,1089,1088,1087,1086,1085,1084,1083,1082,1081,1080,1079,1078,1077,1076,1075,1074,1073,1072,1071,1070,1069,1068,1067,1066,1065,1064,1063,1062,1061,1060,1059,1058,1057,1056,1055,1054,1053,1052,1051,1050,1049,1048,1047,1046,1045,1044,1043,1042,1041,1040,1039,1038,1037,1036,1035,1034,1033,1032,1031,1030,1029,1028,1027,1026,1025,1024,1023,1022,1021,1020,1019,1018,1017,1016,1015,1014,1013,1012,1011,1010,1009,1008,1007,1006,1005,1004,1003,1002,1001,1000,999]
def t5_5 : List (List Nat) := [[1176,314,265],[1176,329,265],[1176,329,314],[1176,717,254],[1176,732,271],[1176,732,314],[1176,732,329],[1176,732,529],[1176,732,545],[1175,630,539],[1175,730,245],[1175,730,528],[1173,254,213],[1173,315,269],[1173,326,265],[1173,567,466],[1173,567,527],[1173,605,529],[1173,976,810],[1173,1008,916],[1173,1064,1034],[1172,528,514],[1172,566,468],[1172,566,526],[1172,566,539],[1172,1061,775],[1172,1061,938],[1166,706,200],[1166,706,248],[1166,720,215],[1166,720,410],[1166,720,545],[1166,733,269],[1165,332,317],[1165,709,247],[1165,718,255],[1165,718,546],[1164,707,246],[1163,300,245],[1162,299,243],[1162,557,492],[1162,557,539],[1162,845,776],[1161,301,200],[1161,301,242],[1161,556,441],[1161,556,450],[1161,556,540],[1161,584,514],[1154,408,216],[1154,718,255],[1154,718,315],[1154,718,546],[1154,718,605],[1153,252,242],[1153,329,199],[1153,329,215],[1153,329,264],[1153,388,329],[1153,410,217],[1153,410,329],[1153,633,608],[1153,706,254],[1153,717,199],[1153,717,254],[1153,717,514],[1153,717,706],[1153,732,215],[1153,732,329],[1153,732,529],[1153,1008,888],[1153,1008,916],[1152,285,213],[1152,285,253],[1151,284,215],[1151,284,252],[1151,529,468],[1151,845,790],[1151,1009,885],[1151,1009,918],[1147,255,215],[1147,410,255],[1147,633,608],[1147,692,200],[1147,692,389],[1147,692,516],[1147,732,215],[1147,732,271],[1147,732,529],[1146,204,199],[1146,301,200],[1146,301,242],[1146,301,265],[1146,389,201],[1146,389,301],[1146,395,206],[1146,395,388],[1146,584,514],[1146,584,527],[1146,706,200],[1146,706,204],[1146,706,248],[1146,706,301],[1146,706,516],[1146,706,584],[1146,733,269],[1146,733,301],[1146,733,530],[1146,1064,1034],[1145,276,200],[1145,276,204],[1145,276,265],[1145,492,441],[1145,492,450],[1145,585,441],[1145,585,511],[1145,585,529],[1145,918,810],[1079,1049,666],[1076,1046,660],[1076,1046,961],[1073,1043,665],[1070,315,269],[1070,779,514],[1070,818,605],[1070,1040,659],[1070,1040,951],[1067,1037,653],[1067,1037,950],[1061,1031,939],[1058,1028,938],[1021,640,363],[1019,638,357],[1019,929,215],[1019,929,315],[1019,929,605],[1019,929,824],[1015,606,544],[1015,924,217],[1015,924,468],[1015,924,606],[1015,924,818],[1009,918,810]]
def q5_5 : List (List Nat) := [[1176,329,314,265],[1176,732,329,314],[1153,717,706,254],[1153,732,329,215],[1146,706,301,200]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_5 : Verified tab5 i5_5 t5_5 q5_5 := ⟨by decide +kernel,by decide +kernel⟩
def i5_6 : List Nat := [998,997,996,995,994,993,992,991,990,989,988,987,986,985,984,983,982,981,980,979,978,977,976,975,974,973,972,971,970,969,968,967,966,965,964,963,962,961,960,959,958,957,956,955,954,953,952,951,950,949,948,947,946,945,944,943,942,941,940,939,938,937,936,935,934,933,932,931,930,929,928,927,926,925,924,923,922,921,920,919,918,917,916,915,914,913,912,911,910,909,908,907,906,905,904,903,902,901,900,899,898,897,896,895,894,893,892,891,890,889,888,887,886,885,884,883,882,881,880,879,878,877,876,875,874,873,872,871,870,869,868,867,866,865,864,863,862,861,860,859,858,857,856,855,854,853,852,851,850,849,848,847,846,845,844,843,842,841,840,839,838,837,836,835,834,833,832,831,830,829,828,827,826,825,824,823,822,821,820,819]
def t5_6 : List (List Nat) := [[996,633,608],[994,630,440],[994,630,468],[994,630,605],[994,817,543],[994,817,630],[992,627,441],[992,627,602],[992,779,627],[992,818,627],[992,921,893],[986,915,885],[982,577,318],[981,575,315],[981,824,575],[981,855,200],[981,855,784],[980,332,317],[979,315,269],[979,329,199],[979,329,215],[979,329,314],[979,529,468],[979,605,529],[979,779,514],[979,818,529],[979,818,605],[979,850,201],[979,850,441],[979,850,780],[978,326,200],[978,326,311],[978,795,602],[978,795,779],[976,845,776],[975,790,775],[929,824,546],[929,824,606],[924,818,545],[924,818,605],[855,301,200],[855,784,517],[850,585,441],[850,780,516],[850,780,585],[837,769,503],[834,766,502]]
def q5_6 : List (List Nat) := [[979,818,605,529]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_6 : Verified tab5 i5_6 t5_6 q5_6 := ⟨by decide +kernel,by decide +kernel⟩
def i5_7 : List Nat := [818,817,816,815,814,813,812,811,810,809,808,807,806,805,804,803,802,801,800,799,798,797,796,795,794,793,792,791,790,789,788,787,786,785,784,783,782,781,780,779,778,777,776,775,774,773,772,771,770,769,768,767,766,765,764,763,762,761,760,759,758,757,756,755,754,753,752,751,750,749,748,747,746,745,744,743,742,741,740,739,738,737,736,735,734,733,732,731,730,729,728,727,726,725,724,723,722,721,720,719,718,717,716,715,714,713,712,711,710,709,708,707,706,705,704,703,702,701,700,699,698,697,696,695,694,693,692,691,690,689,688,687,686,685,684,683,682,681,680,679,678,677,676,675,674,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,657,656,655,654,653,652,651,650,649,648,647,646,645,644,643,642,641,640,639]
def t5_7 : List (List Nat) := [[818,585,529],[818,605,529],[818,630,605],[817,627,602],[802,533,271],[802,591,217],[800,560,476],[795,779,514],[780,557,492],[779,528,514],[779,584,514],[759,496,248],[759,560,201],[759,560,301],[759,585,441],[745,487,238],[733,315,269],[732,277,215],[732,284,215],[732,329,215],[732,329,314],[732,529,468],[732,605,529],[730,528,466],[730,528,514],[730,566,440],[720,410,217],[719,408,216],[718,255,215],[718,301,215],[718,301,255],[718,314,255],[718,557,468],[717,254,213],[717,254,245],[717,284,199],[717,567,466],[717,706,254],[717,706,284],[717,706,492],[706,276,200],[706,276,204],[706,301,200],[706,326,200],[706,492,441],[706,492,450],[706,557,441],[706,557,492],[696,484,432],[692,301,200],[692,389,201],[692,389,301],[692,395,206],[690,228,200],[690,228,204],[690,585,441],[685,382,196],[684,221,195]]
def q5_7 : List (List Nat) := [[718,301,255,215],[706,557,492,441]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_7 : Verified tab5 i5_7 t5_7 q5_7 := ⟨by decide +kernel,by decide +kernel⟩
def i5_8 : List Nat := [638,637,636,635,634,633,632,631,630,629,628,627,626,625,624,623,622,621,620,619,618,617,616,615,614,613,612,611,610,609,608,607,606,605,604,603,602,601,600,599,598,597,596,595,594,593,592,591,590,589,588,587,586,585,584,583,582,581,580,579,578,577,576,575,574,573,572,571,570,569,568,567,566,565,564,563,562,561,560,559,558,557,556,555,554,553,552,551,550,549,548,547,546,545,544,543,542,541,540,539,538,537,536,535,534,533,532,531,530,529,528,527,526,525,524,523,522,521,520,519,518,517,516,515,514,513,512,511,510,509,508,507,506,505,504,503,502,501,500,499,498,497,496,495,494,493,492,491,490,489,488,487,486,485,484,483,482,481,480,479,478,477,476,475,474,473,472,471,470,469,468,467,466,465,464,463,462,461,460,459]
def t5_8 : List (List Nat) := [[630,605,540],[627,602,539],[591,532,269],[591,532,476],[585,529,468],[575,315,269],[566,526,511],[560,301,255],[560,495,246],[560,495,301],[560,495,445],[559,455,444],[557,492,441],[556,450,440],[532,315,269]]
def q5_8 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_8 : Verified tab5 i5_8 t5_8 q5_8 := ⟨by decide +kernel,by decide +kernel⟩
def i5_9 : List Nat := [458,457,456,455,454,453,452,451,450,449,448,447,446,445,444,443,442,441,440,439,438,437,436,435,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,401,400,399,398,397,396,395,394,393,392,391,390,389,388,387,386,385,384,383,382,381,380,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,346,345,344,343,342,341,340,339,338,337,336,335,334,333,332,331,330,329,328,327,326,325,324,323,322,321,320,319,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,285,284,283,282,281,280,279]
def t5_9 : List (List Nat) := [[410,301,255],[395,388,276],[389,277,228],[329,314,265],[326,311,264],[301,255,215],[284,252,242]]
def q5_9 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_9 : Verified tab5 i5_9 t5_9 q5_9 := ⟨by decide +kernel,by decide +kernel⟩
def i5_10 : List Nat := [278,277,276,275,274,273,272,271,270,269,268,267,266,265,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250,249,248,247,246,245,244,243,242,241,240,239,238,237,236,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,211,210,209,208,207,206,205,204,203,202,201,200,199,198,197,196,195,194,193,192,191,190,189,188,187,186,185,184,183,182,181,180]
def t5_10 : List (List Nat) := [[277,228,200],[276,204,199]]
def q5_10 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_10 : Verified tab5 i5_10 t5_10 q5_10 := ⟨by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def indices5 := (((i5_0 ++ i5_1) ++ (i5_2 ++ (i5_3 ++ i5_4))) ++ ((i5_5 ++ (i5_6 ++ i5_7)) ++ (i5_8 ++ (i5_9 ++ i5_10))))
def cs5_3 := (((t5_0 ++ t5_1) ++ (t5_2 ++ (t5_3 ++ t5_4))) ++ ((t5_5 ++ (t5_6 ++ t5_7)) ++ (t5_8 ++ (t5_9 ++ t5_10))))
def cs5_4 := (((q5_0 ++ q5_1) ++ (q5_2 ++ (q5_3 ++ q5_4))) ++ ((q5_5 ++ (q5_6 ++ q5_7)) ++ (q5_8 ++ (q5_9 ++ q5_10))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem good5 : Verified tab5 indices5 cs5_3 cs5_4 := (Verified.pair (Verified.pair (Verified.pair ok5_0 ok5_1) (Verified.pair ok5_2 (Verified.pair ok5_3 ok5_4))) (Verified.pair (Verified.pair ok5_5 (Verified.pair ok5_6 ok5_7)) (Verified.pair ok5_8 (Verified.pair ok5_9 ok5_10))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ix5 : firstList tab5.n = indices5 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all5_3 : tab5.allCliques 3 = cs5_3 := good5.three ix5
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all5_4 : tab5.allCliques 4 = cs5_4 := good5.four all5_3
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem enumeration5 : (List.range tab5.n).map tab5.get = enumerate perm5 perm5 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def tbl5 : Lists := ⟨cs5_3,cs5_4⟩
end J.Cut.Ordered.Two.Local

namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local J.Cut.Graph
open J.Cut.Ordered.Two.Local.GraphTable
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def graph (t : Nat) : GraphTable :=
  if t = 0 then tab0 else if t = 1 then tab1 else if t = 2 then tab2 else tab5
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def listTab (t : Nat) : Lists :=
  if t = 0 then tbl0 else if t = 1 then tbl1 else if t = 2 then tbl2 else tbl5
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def locals (t i : Nat) := if t < i then i-1 else i
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def hist (d : Nat) := (List.range 7).map (locals d)
structure Wing where
  u : Nat
  v : Nat
  outer : Bool
  t : Nat
  fill : Nat
  cross : Nat
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.g (a : Wing) := graph a.t
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.c (a : Wing) := listTab a.t
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.lift (a : Wing) (j : Nat) := coord a.fill j
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.rank (a : Wing) (j : Nat) := J.Cut.Ordered.Two.Local.level a.cross j
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.code (a : Wing) (j : Nat) := a.lift (locals a.t j)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.valid (a : Wing) (d : Nat) :=
  decide (a.t = 0 ∨ a.t = 1 ∨ a.t = 2 ∨ a.t = 5) &&
  ((List.range 5).map a.code == ((hist d).erase a.u).erase a.v) &&
  (List.range 5).all fun i =>
    (List.range 5).all fun j => decide (i < j → a.lift i < a.lift j)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def respects (a b : Wing) :=
  (List.range 5).all fun i =>
    decide (a.rank i < 11) &&
    (List.range 5).all fun j =>
      (decide (a.rank i ≤ 2*j+1) == decide (a.lift i ≤ b.lift j)) &&
      (decide (2*j+1 ≤ a.rank i) == decide (b.lift j ≤ a.lift i))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
abbrev Key := Nat × Nat × Nat × Nat × Nat
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def allowed (d a b c e : Nat) :=
  decide (d < 3 ∧ a < b ∧ a < c ∧ b < e ∧ c < e ∧ (b ≠ c ∨ b = d) ∧
    (e < 6 ∨ d = 6))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def keys : List Key :=
  (List.range 7).flatMap fun d => (List.range 7).flatMap fun a =>
  (List.range 7).flatMap fun b => (List.range 7).flatMap fun c =>
  (List.range 7).filterMap fun e =>
    if allowed d a b c e then some (d,a,b,c,e) else none
structure Scene where
  d : Nat
  a : Wing
  b : Wing
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Scene.key (s : Scene) : Key := (s.d,s.a.u,s.b.u,s.b.v,s.a.v)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Scene.valid (s : Scene) :=
  s.a.outer && (!s.b.outer) && s.a.valid s.d && s.b.valid s.d &&
  respects s.a s.b && respects s.b s.a
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
abbrev Masks := GraphTable
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Masks.look (B : Masks) (_n i j k : Nat) := B.fetch (400+55*i+11*j+k)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def acceptAt (G : GraphTable) (i p s j : Nat) :=
  union (fun q => union (fun t =>
    if compatible i p s j q (2*t+1) then G.raw j q t else 0) 5) 5
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def expectAt (G : GraphTable) (i p s : Nat) :=
  acceptAt G i p s 0 &&& acceptAt G i p s 1 &&& acceptAt G i p s 2 &&&
  acceptAt G i p s 3 &&& acceptAt G i p s 4
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def test (B : Masks) (G : GraphTable) :=
  (List.range 5).all fun i => (List.range 5).all fun p =>
    (List.range 11).all fun s => B.look G.n i p s == expectAt G i p s
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def item (B : Masks) (n c v i : Nat) :=
  B.look n i (col v i) (J.Cut.Ordered.Two.Local.level c (sym v i))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def adjacent (B : Masks) (n c v : Nat) :=
  item B n c v 0 &&& item B n c v 1 &&& item B n c v 2 &&&
  item B n c v 3 &&& item B n c v 4
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def common (B : Masks) (G F : GraphTable) (c : Nat) : List Nat → Nat
  | [] => F.initial
  | x::xs => adjacent B F.n c (G.get x) &&& common B G F c xs
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def pairs (B : Masks) (G F : GraphTable) (c d : Nat) (L : List (List Nat)) :=
  L.flatMap fun xs =>
    (Low.visit F.lookup F.n F.lower d (common B G F c xs)).map fun ys => (xs,ys)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def joined (M : Nat → Masks) (a b : Wing) :=
  ((pairs (M a.t) b.g a.g b.cross 2 b.c.quads).map Prod.swap ++
   pairs (M b.t) a.g b.g a.cross 3 a.c.triples) ++
   pairs (M b.t) a.g b.g a.cross 2 a.c.quads
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.cell (a : Wing) (v i : Nat) :=
  if i < 5 then col v i + 8 * a.lift (sym v i)
  else if i = 5 then (if a.outer then 5 else 6) + 8*a.u
  else (if a.outer then 6 else 5) + 8*a.v
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.line (a : Wing) (v : Nat) :=
  digits 6 ((List.range 7).map fun i => a.cell v i % 64)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.rows (a : Wing) (L : List Nat) := L.map fun x => a.line (a.g.get x)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def msg (s : Scene) (q : List Nat × List Nat) :=
  digits 42 (s.a.rows q.1 ++ s.b.rows q.2)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def rawList (M : Nat → Masks) (s : Scene) := (joined M s.a s.b).map (msg s)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def idx (x i : Nat) : Fin 6 := ⟨coord x i % 6,Nat.mod_lt _ (by decide)⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def square (x : Nat) : Rect := (idx x 0,idx x 1,idx x 2,idx x 3)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def whole (m : Nat) (h : Fin 6) := (m >>> (42*h.val)) % 4398046511104
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def aligns (m n c : Nat) :=
  (List.finRange 6).all fun h => whole m h == whole n (idx c h.val)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def aCount (m : Nat) : Nat :=
  (bif Nat.beq ((m >>> 30) % 8) 5 then 1 else 0) +
  (bif Nat.beq ((m >>> 72) % 8) 5 then 1 else 0) +
  (bif Nat.beq ((m >>> 114) % 8) 5 then 1 else 0) +
  (bif Nat.beq ((m >>> 156) % 8) 5 then 1 else 0) +
  (bif Nat.beq ((m >>> 198) % 8) 5 then 1 else 0) +
  (bif Nat.beq ((m >>> 240) % 8) 5 then 1 else 0)
def skipA (m : Nat) : Bool := decide (aCount m ≠ 3)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def scan : List Nat → List Nat → List Nat → Bool
  | [], _, _ => true
  | m::ms, c::cs, gs =>
    if c < 262144 then
      if skipA m then scan ms cs gs else
      match gs with
      | [] => false
      | n::ns => aligns m n c && scan ms cs ns
    else rect m (square c) && scan ms cs gs
  | _, _, _ => false
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def passes (M : Nat → Masks) (s : Scene) (cs gs : List Nat) :=
  scan (rawList M s) cs gs
end J.Cut.Projected.Batch2

namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local
def mask0 : Masks := tab0
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem tested0 : test mask0 tab0 = true := by decide +kernel
def mask1 : Masks := tab1
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem tested1 : test mask1 tab1 = true := by decide +kernel
def mask2 : Masks := tab2
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem tested2 : test mask2 tab2 = true := by decide +kernel
def mask5 : Masks := tab5
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem tested5 : test mask5 tab5 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def masks (t : Nat) := if t = 0 then mask0 else if t = 1 then mask1 else if t = 2 then mask2 else mask5
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all_tested (t : Nat) : test (masks t) (graph t) = true := by
  unfold masks graph
  split
  · exact tested0
  split
  · exact tested1
  split
  · exact tested2
  exact tested5
end J.Cut.Projected.Batch2

namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def commands (n word : Nat) := (List.range n).map fun j =>
  (0x102a220568c08d080d1102222056440b088163102c66058d408c8811a302c4605882c688 >>> (19*((word >>> (8*j))%256)))%524288
def scene0 : Scene := ⟨0,⟨0,3,true,5,0x5888,0x75221⟩,⟨1,2,false,0,0x7b18,0xa9761⟩⟩
def cmd0 := commands 13 0
def scene1 : Scene := ⟨0,⟨0,4,true,5,0x5688,0x73221⟩,⟨1,2,false,0,0x7b18,0xa9871⟩⟩
def cmd1 := commands 7 0
def scene2 : Scene := ⟨0,⟨0,5,true,5,0x4688,0x53221⟩,⟨1,2,false,0,0x7b18,0xaa971⟩⟩
def cmd2 := commands 4 0
def scene3 : Scene := ⟨0,⟨0,4,true,5,0x5688,0x74321⟩,⟨1,3,false,0,0x7b10,0xa9851⟩⟩
def cmd3 := commands 37 0
def scene4 : Scene := ⟨0,⟨0,5,true,5,0x4688,0x54321⟩,⟨1,3,false,0,0x7b10,0xaa951⟩⟩
def cmd4 := commands 5 0
def scene5 : Scene := ⟨0,⟨0,5,true,5,0x4688,0x65321⟩,⟨1,4,false,0,0x7ad0,0xaa751⟩⟩
def cmd5 := commands 226 0x70000000000000000000000000000000000000000000000000000000006050200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000001040100000000000000000000000000000000000000000000000000030000000000000000000000000000000003000000000000000000000000000000000000000000000000020000000001000000000000000000000000000000
def scene6 : Scene := ⟨0,⟨0,3,true,5,0x5888,0x75221⟩,⟨2,1,false,0,0x7b18,0xa9761⟩⟩
def cmd6 := commands 13 0
def scene7 : Scene := ⟨0,⟨0,4,true,5,0x5688,0x73221⟩,⟨2,1,false,0,0x7b18,0xa9871⟩⟩
def cmd7 := commands 7 0
def scene8 : Scene := ⟨0,⟨0,5,true,5,0x4688,0x53221⟩,⟨2,1,false,0,0x7b18,0xaa971⟩⟩
def cmd8 := commands 4 0
def scene9 : Scene := ⟨0,⟨0,4,true,5,0x5688,0x74431⟩,⟨2,3,false,0,0x7b08,0xa9831⟩⟩
def cmd9 := commands 7 0
def scene10 : Scene := ⟨0,⟨0,5,true,5,0x4688,0x54431⟩,⟨2,3,false,0,0x7b08,0xaa931⟩⟩
def cmd10 := commands 53 0x300030808000000000000000000
def scene11 : Scene := ⟨0,⟨0,5,true,5,0x4688,0x65431⟩,⟨2,4,false,0,0x7ac8,0xaa731⟩⟩
def cmd11 := commands 24 0x80000000000000000000000000000000000000005
def scene12 : Scene := ⟨0,⟨0,4,true,5,0x5688,0x74321⟩,⟨3,1,false,0,0x7b10,0xa9851⟩⟩
def cmd12 := commands 37 0
def scene13 : Scene := ⟨0,⟨0,5,true,5,0x4688,0x54321⟩,⟨3,1,false,0,0x7b10,0xaa951⟩⟩
def cmd13 := commands 5 0
def scene14 : Scene := ⟨0,⟨0,4,true,5,0x5688,0x74431⟩,⟨3,2,false,0,0x7b08,0xa9831⟩⟩
def cmd14 := commands 7 0
def scene15 : Scene := ⟨0,⟨0,5,true,5,0x4688,0x54431⟩,⟨3,2,false,0,0x7b08,0xaa931⟩⟩
def cmd15 := commands 53 0x300030808000000000000000000
def scene16 : Scene := ⟨0,⟨0,5,true,5,0x4688,0x66531⟩,⟨3,4,false,0,0x7a88,0xaa531⟩⟩
def cmd16 := commands 18 0x8050000050205010100000808080000
def scene17 : Scene := ⟨0,⟨0,5,true,5,0x4688,0x65321⟩,⟨4,1,false,0,0x7ad0,0xaa751⟩⟩
def cmd17 := commands 226 0x70000000000000000000000000000000000000000000000000000000006050200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000001040100000000000000000000000000000000000000000000000000030000000000000000000000000000000003000000000000000000000000000000000000000000000000020000000001000000000000000000000000000000
def scene18 : Scene := ⟨0,⟨0,5,true,5,0x4688,0x65431⟩,⟨4,2,false,0,0x7ac8,0xaa731⟩⟩
def cmd18 := commands 24 0x80000000000000000000000000000000000000005
def scene19 : Scene := ⟨0,⟨0,5,true,5,0x4688,0x66531⟩,⟨4,3,false,0,0x7a88,0xaa531⟩⟩
def cmd19 := commands 18 0x8050000050205010100000808080000
def scene20 : Scene := ⟨0,⟨1,4,true,0,0x7ad0,0x97441⟩,⟨2,3,false,0,0x7b08,0x97621⟩⟩
def cmd20 := commands 1 0
def scene21 : Scene := ⟨0,⟨1,5,true,0,0x78d0,0x95441⟩,⟨2,3,false,0,0x7b08,0x98721⟩⟩
def cmd21 : List Nat := []
def scene22 : Scene := ⟨0,⟨1,5,true,0,0x78d0,0x96541⟩,⟨2,4,false,0,0x7ac8,0x98521⟩⟩
def cmd22 := commands 1 0
def scene23 : Scene := ⟨0,⟨1,4,true,0,0x7ad0,0x97441⟩,⟨3,2,false,0,0x7b08,0x97621⟩⟩
def cmd23 := commands 1 0
def scene24 : Scene := ⟨0,⟨1,5,true,0,0x78d0,0x95441⟩,⟨3,2,false,0,0x7b08,0x98721⟩⟩
def cmd24 : List Nat := []
def scene25 : Scene := ⟨0,⟨1,5,true,0,0x78d0,0x96651⟩,⟨3,4,false,0,0x7a88,0x98321⟩⟩
def cmd25 : List Nat := []
def scene26 : Scene := ⟨0,⟨1,5,true,0,0x78d0,0x96541⟩,⟨4,2,false,0,0x7ac8,0x98521⟩⟩
def cmd26 := commands 1 0
def scene27 : Scene := ⟨0,⟨1,5,true,0,0x78d0,0x96651⟩,⟨4,3,false,0,0x7a88,0x98321⟩⟩
def cmd27 : List Nat := []
def scene28 : Scene := ⟨0,⟨2,5,true,0,0x78c8,0x96631⟩,⟨3,4,false,0,0x7a88,0x98431⟩⟩
def cmd28 := commands 3 0
def scene29 : Scene := ⟨0,⟨2,5,true,0,0x78c8,0x96631⟩,⟨4,3,false,0,0x7a88,0x98431⟩⟩
def cmd29 := commands 3 0
def scene30 : Scene := ⟨1,⟨0,2,true,0,0x7b19,0xa9752⟩,⟨1,1,false,5,0x58d0,0x75320⟩⟩
def cmd30 := commands 55 0x200000000000000000200000000000000000000000000000200040400000000000000000000000000000000000000000000
def scene31 : Scene := ⟨1,⟨0,3,true,0,0x7b11,0xa9732⟩,⟨1,1,false,5,0x58d0,0x75430⟩⟩
def cmd31 := commands 51 0x20300000200000000000000000000000000000000000000000804000000000000000000000000
def scene32 : Scene := ⟨1,⟨0,4,true,0,0x7ad1,0xa9532⟩,⟨1,1,false,5,0x58d0,0x76530⟩⟩
def cmd32 := commands 11 0x2000003000800000000
def scene33 : Scene := ⟨1,⟨0,5,true,0,0x78d1,0xa7532⟩,⟨1,1,false,5,0x58d0,0x87530⟩⟩
def cmd33 := commands 7 0x208080303
def scene34 : Scene := ⟨1,⟨0,3,true,0,0x7b11,0xa9743⟩,⟨1,2,false,5,0x58c8,0x75410⟩⟩
def cmd34 := commands 27 0x8090000000303000000000000000000000000000000
def scene35 : Scene := ⟨1,⟨0,4,true,0,0x7ad1,0xa9543⟩,⟨1,2,false,5,0x58c8,0x76510⟩⟩
def cmd35 := commands 19 0x809000000030300000a0000000400
def scene36 : Scene := ⟨1,⟨0,5,true,0,0x78d1,0xa7543⟩,⟨1,2,false,5,0x58c8,0x87510⟩⟩
def cmd36 := commands 25 0x50000000000080000080300000300080800030b000008080b
def scene37 : Scene := ⟨1,⟨0,4,true,0,0x7ad1,0xa9653⟩,⟨1,3,false,5,0x5888,0x76310⟩⟩
def cmd37 := commands 25 0x90003000000000000000a000000000000000004000000
def scene38 : Scene := ⟨1,⟨0,5,true,0,0x78d1,0xa7653⟩,⟨1,3,false,5,0x5888,0x87310⟩⟩
def cmd38 := commands 95 0x5000000000000000000000000000000000001080003030000000000000000000000000000000000000303000000000000000000000003000000000000010100000000000008080b08000800000008000000000b00000000000b
def scene39 : Scene := ⟨1,⟨0,5,true,0,0x78d1,0xa8753⟩,⟨1,4,false,5,0x5688,0x85310⟩⟩
def cmd39 := commands 142 0x20202000000000404000000000000000000000000000000000000000000000000000000040000000800000000000000000008000000000000000000000000000000000000000b0b00000000000000
def scene40 : Scene := ⟨1,⟨0,3,true,0,0x7b11,0xa9743⟩,⟨2,1,false,5,0x58c8,0x75410⟩⟩
def cmd40 := commands 27 0x8090000000303000000000000000000000000000000
def scene41 : Scene := ⟨1,⟨0,4,true,0,0x7ad1,0xa9543⟩,⟨2,1,false,5,0x58c8,0x76510⟩⟩
def cmd41 := commands 19 0x809000000030300000a0000000400
def scene42 : Scene := ⟨1,⟨0,5,true,0,0x78d1,0xa7543⟩,⟨2,1,false,5,0x58c8,0x87510⟩⟩
def cmd42 := commands 25 0x50000000000080000080300000300080800030b000008080b
def scene43 : Scene := ⟨1,⟨0,4,true,0,0x7ad1,0x97443⟩,⟨2,3,false,1,0x7b08,0x97610⟩⟩
def cmd43 : List Nat := []
def scene44 : Scene := ⟨1,⟨0,5,true,0,0x78d1,0x95443⟩,⟨2,3,false,1,0x7b08,0x98710⟩⟩
def cmd44 := commands 41 0
def scene45 : Scene := ⟨1,⟨0,5,true,0,0x78d1,0x96543⟩,⟨2,4,false,1,0x7ac8,0x98510⟩⟩
def cmd45 := commands 5 0
def scene46 : Scene := ⟨1,⟨0,4,true,0,0x7ad1,0xa9653⟩,⟨3,1,false,5,0x5888,0x76310⟩⟩
def cmd46 := commands 25 0x90003000000000000000a000000000000000004000000
def scene47 : Scene := ⟨1,⟨0,5,true,0,0x78d1,0xa7653⟩,⟨3,1,false,5,0x5888,0x87310⟩⟩
def cmd47 := commands 95 0x5000000000000000000000000000000000001080003030000000000000000000000000000000000000303000000000000000000000003000000000000010100000000000008080b08000800000008000000000b00000000000b
def scene48 : Scene := ⟨1,⟨0,4,true,0,0x7ad1,0x97443⟩,⟨3,2,false,1,0x7b08,0x97610⟩⟩
def cmd48 : List Nat := []
def scene49 : Scene := ⟨1,⟨0,5,true,0,0x78d1,0x95443⟩,⟨3,2,false,1,0x7b08,0x98710⟩⟩
def cmd49 := commands 41 0
def scene50 : Scene := ⟨1,⟨0,5,true,0,0x78d1,0x96653⟩,⟨3,4,false,1,0x7a88,0x98310⟩⟩
def cmd50 := commands 18 0
def scene51 : Scene := ⟨1,⟨0,5,true,0,0x78d1,0xa8753⟩,⟨4,1,false,5,0x5688,0x85310⟩⟩
def cmd51 := commands 142 0x20202000000000404000000000000000000000000000000000000000000000000000000040000000800000000000000000008000000000000000000000000000000000000000b0b00000000000000
def scene52 : Scene := ⟨1,⟨0,5,true,0,0x78d1,0x96543⟩,⟨4,2,false,1,0x7ac8,0x98510⟩⟩
def cmd52 := commands 5 0
def scene53 : Scene := ⟨1,⟨0,5,true,0,0x78d1,0x96653⟩,⟨4,3,false,1,0x7a88,0x98310⟩⟩
def cmd53 := commands 18 0
def scene54 : Scene := ⟨1,⟨1,4,true,5,0x5688,0x74431⟩,⟨2,3,false,1,0x7b08,0xa9831⟩⟩
def cmd54 := commands 52 0
def scene55 : Scene := ⟨1,⟨1,5,true,5,0x4688,0x54431⟩,⟨2,3,false,1,0x7b08,0xaa931⟩⟩
def cmd55 := commands 34 0x200000302000003080000040800000400000000000404040004000000
def scene56 : Scene := ⟨1,⟨1,5,true,5,0x4688,0x65431⟩,⟨2,4,false,1,0x7ac8,0xaa731⟩⟩
def cmd56 := commands 86 0x200000000000000000000050000000008080005000000000000000000000000000000000000060000000000000002000002000000040400000200000302000c08000004000404040200000200000002000004040000
def scene57 : Scene := ⟨1,⟨1,4,true,5,0x5688,0x74431⟩,⟨3,2,false,1,0x7b08,0xa9831⟩⟩
def cmd57 := commands 52 0
def scene58 : Scene := ⟨1,⟨1,5,true,5,0x4688,0x54431⟩,⟨3,2,false,1,0x7b08,0xaa931⟩⟩
def cmd58 := commands 34 0x200000302000003080000040800000400000000000404040004000000
def scene59 : Scene := ⟨1,⟨1,5,true,5,0x4688,0x66531⟩,⟨3,4,false,1,0x7a88,0xaa531⟩⟩
def cmd59 := commands 139 0x200000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000100000800000800050000000006000002020000000000020002000000000000000000000200000000000000000000000000000400000000000000000000000002000c0c00040404040400020002
def scene60 : Scene := ⟨1,⟨1,5,true,5,0x4688,0x65431⟩,⟨4,2,false,1,0x7ac8,0xaa731⟩⟩
def cmd60 := commands 86 0x200000000000000000000050000000008080005000000000000000000000000000000000000060000000000000002000002000000040400000200000302000c08000004000404040200000200000002000004040000
def scene61 : Scene := ⟨1,⟨1,5,true,5,0x4688,0x66531⟩,⟨4,3,false,1,0x7a88,0xaa531⟩⟩
def cmd61 := commands 139 0x200000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000100000800000800050000000006000002020000000000020002000000000000000000000200000000000000000000000000000400000000000000000000000002000c0c00040404040400020002
def scene62 : Scene := ⟨1,⟨2,5,true,1,0x78c8,0x96631⟩,⟨3,4,false,1,0x7a88,0x98431⟩⟩
def cmd62 := commands 22 0
def scene63 : Scene := ⟨1,⟨2,5,true,1,0x78c8,0x96631⟩,⟨4,3,false,1,0x7a88,0x98431⟩⟩
def cmd63 := commands 22 0
def scene64 : Scene := ⟨2,⟨0,3,true,1,0x7b11,0xa9732⟩,⟨1,2,false,5,0x58d0,0x75430⟩⟩
def cmd64 := commands 95 0x80000040d000300000002000000000000000000000000000000000000000000000000000000000000000000000400000a000000000000000000000000000000000000000000000000000004000000
def scene65 : Scene := ⟨2,⟨0,4,true,1,0x7ad1,0xa9532⟩,⟨1,2,false,5,0x58d0,0x76530⟩⟩
def cmd65 := commands 30 0x8000300000000000000000000000000000000000000000000000000
def scene66 : Scene := ⟨2,⟨0,5,true,1,0x78d1,0xa7532⟩,⟨1,2,false,5,0x58d0,0x87530⟩⟩
def cmd66 := commands 36 0x5000000000500000000080000080303000003000000030000000808000808000b000800
def scene67 : Scene := ⟨2,⟨0,4,true,1,0x7ad1,0x97432⟩,⟨1,3,false,1,0x7b10,0x97630⟩⟩
def cmd67 := commands 2 0
def scene68 : Scene := ⟨2,⟨0,5,true,1,0x78d1,0x95432⟩,⟨1,3,false,1,0x7b10,0x98730⟩⟩
def cmd68 := commands 3 0
def scene69 : Scene := ⟨2,⟨0,5,true,1,0x78d1,0x96532⟩,⟨1,4,false,1,0x7ad0,0x98530⟩⟩
def cmd69 := commands 34 0
def scene70 : Scene := ⟨2,⟨0,3,true,1,0x7b11,0xa9732⟩,⟨2,1,false,5,0x58d0,0x75430⟩⟩
def cmd70 := commands 95 0x80000040d000300000002000000000000000000000000000000000000000000000000000000000000000000000400000a000000000000000000000000000000000000000000000000000004000000
def scene71 : Scene := ⟨2,⟨0,4,true,1,0x7ad1,0xa9532⟩,⟨2,1,false,5,0x58d0,0x76530⟩⟩
def cmd71 := commands 30 0x8000300000000000000000000000000000000000000000000000000
def scene72 : Scene := ⟨2,⟨0,5,true,1,0x78d1,0xa7532⟩,⟨2,1,false,5,0x58d0,0x87530⟩⟩
def cmd72 := commands 36 0x5000000000500000000080000080303000003000000030000000808000808000b000800
def scene73 : Scene := ⟨2,⟨0,3,true,1,0x7b11,0xa9743⟩,⟨2,2,false,5,0x58c8,0x75410⟩⟩
def cmd73 := commands 6 0x80900030300
def scene74 : Scene := ⟨2,⟨0,4,true,1,0x7ad1,0xa9543⟩,⟨2,2,false,5,0x58c8,0x76510⟩⟩
def cmd74 := commands 24 0x809000000000000000303000000000000000000000000
def scene75 : Scene := ⟨2,⟨0,5,true,1,0x78d1,0xa7543⟩,⟨2,2,false,5,0x58c8,0x87510⟩⟩
def cmd75 := commands 34 0x2000000080000000000000000000008000003030000030000000800000008000b00
def scene76 : Scene := ⟨2,⟨0,4,true,1,0x7ad1,0xa9653⟩,⟨2,3,false,5,0x5888,0x76310⟩⟩
def cmd76 := commands 2 0
def scene77 : Scene := ⟨2,⟨0,5,true,1,0x78d1,0xa7653⟩,⟨2,3,false,5,0x5888,0x87310⟩⟩
def cmd77 := commands 222 0x3030300000000000000000000000303080800000000000000000000000000000000000008000000000800000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000000000800000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000b0b000000000000
def scene78 : Scene := ⟨2,⟨0,5,true,1,0x78d1,0xa8753⟩,⟨2,4,false,5,0x5688,0x85310⟩⟩
def cmd78 := commands 50 0x403030000000008080000000000000000020000000000000000080000000000000000000000000b
def scene79 : Scene := ⟨2,⟨0,4,true,1,0x7ad1,0x97432⟩,⟨3,1,false,1,0x7b10,0x97630⟩⟩
def cmd79 := commands 2 0
def scene80 : Scene := ⟨2,⟨0,5,true,1,0x78d1,0x95432⟩,⟨3,1,false,1,0x7b10,0x98730⟩⟩
def cmd80 := commands 3 0
def scene81 : Scene := ⟨2,⟨0,4,true,1,0x7ad1,0xa9653⟩,⟨3,2,false,5,0x5888,0x76310⟩⟩
def cmd81 := commands 2 0
def scene82 : Scene := ⟨2,⟨0,5,true,1,0x78d1,0xa7653⟩,⟨3,2,false,5,0x5888,0x87310⟩⟩
def cmd82 := commands 222 0x3030300000000000000000000000303080800000000000000000000000000000000000008000000000800000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000000000800000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000b0b000000000000
def scene83 : Scene := ⟨2,⟨0,5,true,1,0x78d1,0x96653⟩,⟨3,4,false,2,0x7a88,0x98310⟩⟩
def cmd83 := commands 1 0
def scene84 : Scene := ⟨2,⟨0,5,true,1,0x78d1,0x96532⟩,⟨4,1,false,1,0x7ad0,0x98530⟩⟩
def cmd84 := commands 34 0
def scene85 : Scene := ⟨2,⟨0,5,true,1,0x78d1,0xa8753⟩,⟨4,2,false,5,0x5688,0x85310⟩⟩
def cmd85 := commands 50 0x403030000000008080000000000000000020000000000000000080000000000000000000000000b
def scene86 : Scene := ⟨2,⟨0,5,true,1,0x78d1,0x96653⟩,⟨4,3,false,2,0x7a88,0x98310⟩⟩
def cmd86 := commands 1 0
def scene87 : Scene := ⟨2,⟨1,3,true,1,0x7b10,0xa9741⟩,⟨2,2,false,5,0x58c8,0x75421⟩⟩
def cmd87 := commands 6 0
def scene88 : Scene := ⟨2,⟨1,4,true,1,0x7ad0,0xa9541⟩,⟨2,2,false,5,0x58c8,0x76521⟩⟩
def cmd88 := commands 7 0
def scene89 : Scene := ⟨2,⟨1,5,true,1,0x78d0,0xa7541⟩,⟨2,2,false,5,0x58c8,0x87521⟩⟩
def cmd89 : List Nat := []
def scene90 : Scene := ⟨2,⟨1,4,true,1,0x7ad0,0xa9651⟩,⟨2,3,false,5,0x5888,0x76321⟩⟩
def cmd90 := commands 115 0x800000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def scene91 : Scene := ⟨2,⟨1,5,true,1,0x78d0,0xa7651⟩,⟨2,3,false,5,0x5888,0x87321⟩⟩
def cmd91 := commands 23 0x204000000000000000000000000000000000000
def scene92 : Scene := ⟨2,⟨1,5,true,1,0x78d0,0xa8751⟩,⟨2,4,false,5,0x5688,0x85321⟩⟩
def cmd92 := commands 149 0x20000000200000000000000000000000008000004000000000000000000000000020200000300000000000000000000000004090004000209090300000000000d000300000000000000000000000000000000000000000000000000000000000e00040000000a000000000000000004000000000000000000000000000000000000000000000000000000000000000000
def scene93 : Scene := ⟨2,⟨1,4,true,1,0x7ad0,0xa9651⟩,⟨3,2,false,5,0x5888,0x76321⟩⟩
def cmd93 := commands 115 0x800000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def scene94 : Scene := ⟨2,⟨1,5,true,1,0x78d0,0xa7651⟩,⟨3,2,false,5,0x5888,0x87321⟩⟩
def cmd94 := commands 23 0x204000000000000000000000000000000000000
def scene95 : Scene := ⟨2,⟨1,5,true,1,0x78d0,0x96651⟩,⟨3,4,false,2,0x7a88,0x98321⟩⟩
def cmd95 := commands 17 0
def scene96 : Scene := ⟨2,⟨1,5,true,1,0x78d0,0xa8751⟩,⟨4,2,false,5,0x5688,0x85321⟩⟩
def cmd96 := commands 149 0x20000000200000000000000000000000008000004000000000000000000000000020200000300000000000000000000000004090004000209090300000000000d000300000000000000000000000000000000000000000000000000000000000e00040000000a000000000000000004000000000000000000000000000000000000000000000000000000000000000000
def scene97 : Scene := ⟨2,⟨1,5,true,1,0x78d0,0x96651⟩,⟨4,3,false,2,0x7a88,0x98321⟩⟩
def cmd97 := commands 17 0
def scene98 : Scene := ⟨2,⟨2,5,true,5,0x4688,0x66531⟩,⟨3,4,false,2,0x7a88,0xaa531⟩⟩
def cmd98 := commands 263 0x100000000000000000000000000000000000000000000000000000005000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000606000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c030004000000000000000000000000000000000000000000000000000000000000000000000000000000000108000200000000000000000000000000000000000000000000000000
def scene99 : Scene := ⟨2,⟨2,5,true,5,0x4688,0x66531⟩,⟨4,3,false,2,0x7a88,0xaa531⟩⟩
def cmd99 := commands 263 0x100000000000000000000000000000000000000000000000000000005000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000000000606000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c030004000000000000000000000000000000000000000000000000000000000000000000000000000000000108000200000000000000000000000000000000000000000000000000
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def scenes : List Scene := [scene0,scene1,scene2,scene3,scene4,scene5,scene6,scene7,scene8,scene9,scene10,scene11,scene12,scene13,scene14,scene15,scene16,scene17,scene18,scene19,scene20,scene21,scene22,scene23,scene24,scene25,scene26,scene27,scene28,scene29,scene30,scene31,scene32,scene33,scene34,scene35,scene36,scene37,scene38,scene39,scene40,scene41,scene42,scene43,scene44,scene45,scene46,scene47,scene48,scene49,scene50,scene51,scene52,scene53,scene54,scene55,scene56,scene57,scene58,scene59,scene60,scene61,scene62,scene63,scene64,scene65,scene66,scene67,scene68,scene69,scene70,scene71,scene72,scene73,scene74,scene75,scene76,scene77,scene78,scene79,scene80,scene81,scene82,scene83,scene84,scene85,scene86,scene87,scene88,scene89,scene90,scene91,scene92,scene93,scene94,scene95,scene96,scene97,scene98,scene99]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem scene_keys : scenes.map Scene.key = keys := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem scene_valid : scenes.all Scene.valid = true := by decide +kernel
end J.Cut.Projected.Batch2

namespace DiffWalk.Cat
def pairData0 (i : Nat) := (0x84049c2c00106a404b8886c15000192129038886c150001068990345a9002c00088d27018484dc0800108c970284049c2c00108c97026634803000106a42c16630125000108da0546910244c001045b9024236815000108d170262348150002141c4c242345c0800106644c24236815000106644c24236815000104646c26630125000104646c241a9014c00104646c242348170001045b9028906c15000188d20546234815000184644c26634805000106a44c166348050001045b90241a8c15000104637026634805000108d27014226c150001045b90242349c0400106a44c142b68150001045ab0362b481500018452b0366b480500010ad270142b48170001066c4c242b49c0400106ac4c166b01250001046c6c266b012500010ada05442b68150001046c6c242b45c08001066c4c242b68150001066c4c242b681500010ad1702a906c1500018ad205442b48170001045bb0241ab014c001046c6c266c4804c0010b126c162b48150001846c4c2ad049c040018b124c142b481900010463b0282b48150002046c4c26488d25000106a32546632125000108da25466321250001045a90b6484a44c001045b90a42348970001045b90a42225370001045b90a6488d250001069190b62348950001845290b62348950002141270b41a25390001045b2a442225370001046329c8116ca50002045270b42225b50001065290b6222535000184632944118ca70001045a90b42225370001065290b6118ca50001845290ba906c9500018ad225441ab094c001046c6caa906c950002a41170b42c6894c0010b116caad0689500018b1148b88846c4c00108d1b0aa509122c0020b1148b8506ca5000188d12948906c95000188d225441a2644c001045b90a41a9094c00104646ca6489124c00104646ca8506ca50002141270b62344a50002241170b6484a44c00106899136488d250001045a90b4198ca50001089170b4198ca50001065290b42245c2c001066448b42345c2800106644ca42368950001045a90b4226c950001045b90a41a8c950001069190b41a8c950001046370a4226c950001089170b4236895000108d170a4226c950001066448b4236895000106644ca42225b50001066329442b68950001046c6ca42b68950001066c4ca42b68950001066c48b648b124c001046c6ca62b44a50002a41170ba508ca500020ad12948484ac4c0010463b0a42b44a900010891b0b82b48950002941290b82b25250002046c48b42226c4c0010463b0a848b124c0010ad190a848b124c00108ac253422b094c0010ad190aa908c950002142c48ba908c950002a41190ba904642c002142c48b64090a2c00086a404b21a8c13000086899032226c130000888970321a9012c00088c970264090a2c00088c97028886c130002220970388825c0c00192242838886c13000192242832226c150002101270b89101c2c001891204b41a8c13000192129036910242c00106c990284849c0c00108897032226c15000086644c26244812c002121c4c28487130800189094c289101c2c00189094c24226c130001921290384049c2c00084637024226c13000108897036634803000108c97028486d40800188c950221a8c150000846370241a8c13000106899036128c130001848990341a8c13000212127032224c17000086539022226c150000845b90222b68150001902c48b42b68130002a211703a8845c0c001066c28322b48170000866c4c222b68150000846c6c262b48130001846c28342b68130001066c2832198ca50000865290b2118ca70000845a90b62225330001846328c42225b30001066328c88845c2c00106a424b88845c2c001922448b6488ca50001068990b62324a50001848990b62324a50001846428b6488ca50001921290b62324a50002121270b42324a70001068990b42324a70001921290b22b45c28000866c4ca648b122c00106ac24ba8845c2c00106ac24b648b132800106ec24a66b212300010ada24ca9121c2c0018b1224b6489122c00106a424b84849c2c001846428b84849c2c001088970b84849c2c001066428b42b24a700019212b0b42b24a70001066c28b22226c4c0008463b0a42b24a900021212b0bac84642800108ec24aad1224280010b2324a86c2122c002a42424b86c21328002b42424aa508ca300020ad128c6484a42c001068990b42225c2c001066428ba4849c2c001846c28b42b24a700010689b0b62b24a50001846c28ba484a42c002046c28b42b24a900010889b0b82b24a50002046c28b848b122c00108ac24ba884642c00108ac24ba884642c002122c48b86c21b28002b62424a62b24a900018889b0b82b24a70002066c28b86c21b280018b2324aad9224280018b2324aad9224280021b086ca21a8c150001901290b22348170001168090b84049c2c00086644c222368150001101a90b22348170001901290b21a8c150001168090b2128c170001948090b22348170000845b9026234813000212127038486940c00106642838486d40800106642c2623481300018464283640b122c000846c6c2a8845c0c0018b112836404a42c000845b9026484a40c001068990342328170001948090b6520242c001025b90242328170001025b9026404a42c00106c990262328150002121370284849c0c00184642838484dc0800184642c26232815000184642c242325c0800192244c289101c2c00192244c28886c15000192244c241a9012c00108c970289101c2c00108c97028886c15000108c970289101c2c00106a404b8886c15000106a404b8886c150002244070b41a9012c00192244c2ac8481700019b0029366c0122c0010b1a04b42c6812c002b211702ac868150002b21170266c0122c0010b096c266c00a4c0010b096c2ac8481700010b096c262c4812c002b409702ad025c080018b094c2ac8681500010b1a04b22349c0400086a44c18886d40400106a42c142c6812c0010b096c262c4812c0018b094c2ac8481700018b1204bac8481900021b00293ac8481900010b098c2ad0264080020b094c282c4812c0020b094c2 >>> (72*i)) &&& 4722366482869645213695
def pairData1 (i : Nat) := (0x211b1308000889b054211b1308002101b294409b130800198c0294411b0a0c00106a304c411b0a0c002221b054411b0a0c00198c0294211b130800086a3054211b13080019023294411b0a0c00216804cc411b0a0c001089b04c411b0a0c00198804cc411b0b0800216802d442c25308002101270b42c25308002101b29422c49304002225b01442c2530800106a404b42c4812c00106a404b42c25308002244070b42c4812c002244070b42c25308002221b05442c4812c002221b05442c2530800198c029442c4812c00198c029442c48b0400198d200c42c48b04002245b00c42c2530800198804d442c4812c00198804d442c2530800216804d442c4812c00216804d462c2530800226404d4ad025c0800226404d442c6c908002245b014648b130800198804d4688b014c00108d205c648b130800224404dc41ab012c00224404dc42b25c0800216804d442c25b0800198c049442c25b0800108d205c66c00a4c00108d205c42c25b0800224406d442c6812c00224406d441ab0b04002245b014ac845c0800108da05442c6812c00108da054ac845c0800226404d442c6812c00226404d442c6ca0400198d2014ac849c0400198d2014ac849c0400216804d442c6ca04002245b014ac849c04002245b01462c4812c00216804d462c2530800216804d4423b0908002245b01442b2640800198804d4848b130800216804d4423b0a04002245b014a889130400198d2014a889130400216804d4850b0a0c002a6404d442226c0c002a4406d48484ac0c002a4406d442b264080019ac0494422b012c0019ac0494a910242c002a4406d442b264080010ad205c42b26408002a4406d4422b012c002a4406d442b90a04002a45b01442c8ca04002b45201c848b13080010ada054422b012c0010ada054848b1308002a6404d442b26408002a6404d4422b012c002a6404d442b26408002901a4d442b2640800290124dc888b13040019ad2014ad090a04002b65201462b26408002a6404d48486ec08002a4404dc848b1b080010ad205c8ac21b04002b45201c62b2640800296804d4ae221c04002b6520146488ec08002a4404e482b25c0800298804d442c25b0800108896d442c6812c00108896d4ac845c08002121a4d442c6812c002121a4d462c2530800188894d4ad025c0800188894d442c25b08001046329c66c00a4c001046329c42226c0c00212126d48484ac0c00212126d4a910242c002121a4d4423b090800198c8494423b090800224486d4848b130800108894dc42b2640800108894dc423b01280019212913423b012800108c949cac84a40400108d225cac84a40400212124dc42c8ca0400108896d442b2640800108896d4ac84a40400108896d4422b012c00108896d442c8ca0400212126d442b2640800212126d4422b012c00212126d442c8c908001922349442c8c90800222116d4848b130800188894d4ac84a40400188894d4a910242c00188894d4ac84a40400212126d4a910242c00212126d4ac89120400108c949c848b1308002121a4d4422b012c002121a4d482c2530800206894d4a889130400206894d4a489130800206894d4ad09090800216884d486c2130800216884d4ad090a0400188894d4ad090a0400226484d4ac891204001089b254ac891204002121b494a889130400108da254a8891304002121a4d442c8ca04001046329c42c8ca0400212124dc848b130800212124dc42b2640800212124dc423b0a0400192124e442326c0800192124e489102c2c00192124e462c8ca04002121a4d4623b090800226484d4ac86a40400108894dca886e4040019212913a886e40400108c949ca886e40400212124dca990242c00212124dc848b1b0800212126d4a8891b0400108d225c623b0a0400216884d486c6ca0000188894d466c8ca00001046329c888b1b04001922c493888b1b040010ad225cac86a404002b21149c86c01b28002b21149c62b90908002a6484d462c8c908002b64849486c21b08002b6484948886ec04002b2114a482c6c90800298c849462c4530800216884d462c4930400226484d4411b1b0800108896d442b6815000108896d442c6d20400108c949c42c49b0400108d225c42c6814c00108c949c419b1308002121a4d442b45c08002121a4d462c4930400188894d462b4815000188894d462c4530800226484d442c49b04001046329c411b1b08001046329c663b120000198c8494663b120000224486d4662b130000198884d466c8d200001922349466c8d20000222116d485ab130000216884d486c6d200002121b49486c69300002121a4d4422b1b04002a4486d4422b1b040010ac949c42b6a4040010ac949c622b1304002a6484d4a908dc04002a6484d4422b1b04002a2116d442b6a404002a2116d442b6a404002a6484d466202c4c0010ac94a442b681900010ac94a441a8ec040010ad22644198ec08002a2114e4422b1b04002122c49342b6a404002122c493422b1b04002a21191342b6a404002a211913a990244c002a211913819b130800298884d4811b1b080029223494850b1b08002a42325462b46408002a423254a908dc040021ac8494850b1b080021ac849462b464080021ac8494211b0a0c001902328c211b0a0c002101b28c22c25308001902428b22c25308002200970b42c24a0c002221b04c42c24a0c00198c028c22c4812c00222406d442c24a0c00106a304c42c24a0c00224406cc22c2530800086a305422c25308001902329442c24a0c00216804cc42c24a0c001089b04c42c24a0c00198804cc22c25308000889b05422c25308002101b294b082530800106a404bb0825308002244070bb0825308002321205cb0825308002344029cb082530800198c0294b082530800216c0294b0825308002221b05442c24b08001089b04c209b1b0800118c029c21ab012c00088d205c21ab012c00220094dc22b25c0800086a305422b25c080019023294648b0a0c00198804cc648b0b08002245b00c22c6ca0400198c029462c24b0800188d204c62c24a0c00188d204c62c24a0c00216804cc22b26408000889b05422b26408002101b29422b26408002101329c848b0a0c00214806cc848b0a0c00216804cc22b264080008ada05422b26408002a0096d4222b012c002a0096d422b26408002a0094dc222b012c002a0094dc848b0a0c0010ada04c848b0a0c002a6404cca882640c002a6404cc848b0a0c002a4406cca882640c002a4406ccb08253080019223294b082530800108c929cb082530800222094dcb082530800188c9294b0825308002121b29422b2640800088894dc222b012c00088894dc22b2640800088896d4222b012c00088896d4848b0a0c00212126cca882640c00212126cc848b0a0c002121a4cca882640c002121a4cc648b1308001922329442c25b080019223294648b130800108c929c42c25b0800108c929c41ab012c00108c929c42c25b0800222096d4648b130800222094dc41ab012c00222094dc42b25c08002121b29442c6ca04002121270b42c6ca04002121b29442c6c908002221170bac845c08002221170b42c6c908002221b254ac845c08002221b25462c2530800188c929462c4812c00188c929462c25308002121b29462c4812c002121b294888b1304001922329442b264080019223294423b0a0400222096d4423b0a0400108c929c888b130400108c929c42b2640800222096d4423b0a04002121329c423b0a0400222094dc888b130400222094dc848b1308002121b29442b90a04002121270b42b90a04002121b294a889130400188c929486c4802c002121b294a8891304002121b294222b13040008ada254848b1308002a2094dc423b0908002a21b254888b1304002b21225ca910242c002a2096d4422b090c002a4486cc86c21308002a6c825466c8ca00001922329466c8ca0000222096d486c6ca00002121b2946488ec08002a2094dca886e404002a2094dca990242c002a2094dca488dc080018ac9294848b1b08002a2096d46408ec280008ac94a48486ec08002a2094e4888b1b04002222c253a486e4080020ac92948ac21b040022b08253aa321c04002a8c825486c21b08002a8c8254ae221c04002b888254819b0a0c00298884cc41a8ec04002a2094dc622b1304002921b2944226ec04002a2094e44198ec08002a2094e462b46408002a223254422b1b04002a21190b42b6a404002a21190b422b1b04002a22325442b6a404002a22325481ab13040029223294811b1b0800292232946118ec08002a2096e4819b1308002922329c62c8d204002b64890aad06a404002b64890a62c8d204002b88825cad06a404002b88825c62c8d2040022b0825bad891204002b88825c223b010800220096d422c8c10800222406d422c8c10800222404dc223b010800088d205c223b010800220094dca889010c00108da04cac890108001089b04ca889010c00188d204ca889010c00216804ccac890108001889304c223b0108002b00949ca889010c002a6404cc42c6c10800108ca05c42c6c10800222404dc41bb010800220094dc42c6c10800106a404b66c0130800106a404b42c6c108002244070b66c01308002244070b42c6c108002221b05466c01308002221b05442c6c10800198c029466c0130800198c029462c4810c00216c029462c4c10800188ca05462c4c10800216802d442c8c108002b64029442c8c1080019b0048b42c8c108002b21a05442c8c108002b21205c42c8c108002b44029cad0901080018b1204bad090108002b64029462c8c108002b44029c62c8c108002b21205c62c8c108002b4402a466c02308002b4402a482c6c1080020b1204b82c6c108002b840294 >>> (72*i)) &&& 4722366482869645213695
def pairData2 (i : Nat) := (0xa890135000104ac04ba80253500008ad2054a91013300010ad204ca80253500010b1204bac9480500011b1200bad148030002b212501a9100b50002a213054ad100a500010b1204bad100a50002b21205466c4802c0019b084c2a896c0500019b1200b66c4802c002b212701a907012c0018b1204ba9101c2c00106ac04b86b00a50002a409903a802644c002102c29386b00a700021680b0ba5a0242c002921b90266b00a900019880b0ba6201c2c0029223702ac8481500010b1204b66c0122c0010b1a04bac8681500010b1a04bad900a500010b1a04b62c4812c002b409702ad900a50002b409702ac8481700019b00293ad100a700019b00293a888c1500010ac990286b00a500010ac9902891b002c002b448902888b014c002b44090a8ac0094c002b44090aad1024280021b004caa404a42c00108ac04ba408ca5000108ac04bae224050002b2129018ac4402c002b21190286c4802c002b4489028ac2404c002b46400a82c4812c00292244c2a6300a5000292244c286c4802c0021b084c2aa320150002a42404b8ac4402c0022b084c1aa3009500021b004ca8ac2404c002b21290186c4802c002b212901a910242c0010ac9902ad100a90002222c4c1ac8481900022440b0bad100a900022440b0ba888c15000108ac04b86c6802c002a22370186c6802c002b21a90185ab002c002b688901899b002c002b648902ae2240700021b1a00bae22407000198ac00baa3240700021b1b00aaa32407000198ec00aaa3009700021b006ca85ab002c002a8c87018ab009700019ac090aad9024280021b006caae2009700021b006caa999002c0021ac8702ad9224080021b086c286c6802c0021b086c2ada0099000198c0b0aa5a9002c00298c8702ada44050002b41170266b012500010ada054a9101b500010ada054ad1012700019b0049342b681500010ad1702a99013500010ad1702ad948050002b412701a9901350002a41b054ad068150002b411702ad1480700019b1201342b4817000106ac053a9101b500019ac0494a99013500010ada054ad16a400002246c6c0a916e4000019ad2900ada464000022b116c0a918dc000021ad2700ae245c00002b664480aa345c00002a6644c0a918c0700010ada90186b68050002a423701a998c050002a42370182b681500020ad1702a9101b900010ada064a9101b900021680b13662b004c0010ada901a990244c0010ada90186b012700010ae205ca626c050002941b90262b881500018ad190286b680500018ad1902a998c0500018ad1902a80253300008ad204cac900a500011b0028bad100a30002b21204cac024a500008b1204bac848130002b209502ac900a7000086ac04bac024a70001902c28ba8025c2c00086ac04b66b00a30002a209703ada24030002b209702a8901c2c0019b0028ba9900b30002a21b04ca886c130002a209703a8025c2c001902c28b66b00a30002a21b04cb1100a2c002c21204b840b0a2c00088ac04ba802642c00088ac04ba888c130002a20990386b00a30002a209903a802642c002102c28b86b00a30002a22304cada24050002b21270166b00a5000106ac04bada240500019b1200bac84817000106ac04bad100a7000106ac04bad900a50002b21270166c0122c002b211702ada00950002b211702a9101c2c0018b1204ba886c1500018b1204bada00950002b44070aac8681500019b0048bad900a50002b21a05466b00a50002a21b054ad900a500018b1204ba886c150002a44070bad100a70002b21205cada009500019b0048bae2240500021b1200bac84a404002222c4c1891b002c002222c4c18ab24050002246c00ba910242c002a213901aa32405000214ac00ba919002c002a2244c186b00a5000108ac04b86b00a50002a2244c1aa3240500021b1200b86b00a50002a44090baa324050002a46400b891b002c002b212901a808c950002102c4ca422b012c0010ac9902aa300950002122c4c2ad102428002b212901a918c030002a448903a919002c0021b1200bad100a90002b212064a888c150002a44090ba910242c00108ac04b86b00a50002a223054a6300a500020b1204baa300950002a44090bae2009500021b0048bada264000022b096c0ae225c00002b664280a888c1700019880b0ba6201c2c00188ac04b85ab002c0018ac9902622b012c0018ac9902a990242c00188ac04ba8025b900008ada064663b0028002b21a901ad902428002b21a901a5a0242c00206ac04b66c8c028002b688901a999002c0021b1a00bad9900280021b1b00a82b681300029888703a886c1900021680b0bae200970002b64090a86b00a70002a64090b86b00a70002a22305c86c6802c002b648902a626c0500018ad2901a916c0900019ad2024a99013900010ada06486b012700010ada90186b680500010ada901a998c0500010ada901a5a8c0500020ad2701a6201b500020ada054a918c07000198ac01386c6804c002b41a901ae244070002b41a9018ac4406c002b41a901a9101b900019ac04a4a9101b900018ad206486b01270002a640913a998c0500021ada014a918c0700021ad201c82b681500029423702a62013700020ad205cae2440700021b1a0138ac0012c002b240902ae2001300021b002c2880b012c002b009902aa3001300021b00283ad2001700019b004c2ac048170001902c4c2ad101c080019b004c2ada001500019b004c2a9b00150002a440703ada00150002b4407028ac0014c002b440902ae2001500021b004c2ae200150002b440902ae2001700021b006c2ada001900021b006c2ada001900022b0005bae101c08002b624042ae200170002b640902 >>> (72*i)) &&& 4722366482869645213695
def largeData (i : Nat) := (0xe117c0340e11820800ce16e0140db16e0140da16e0140da16d0140ce1700160db1700160da1700160da16f0160ce16e0160db16e0160da16e0160da16d0160df1760f30ce16e0150db16e0150da16e0150da16d0150e11830260e118206d0e21810230e01790770da17e0f20e01800250da17f0250da17e0250e017b0710da17e0f10e117d0760e117c0720de1750f00e017b06f0e017a07c0e01790750dc1780ef0ce1720190db1720190da1720190da1710190df1770190ce1700190db1700190da1700190da16f0190ce16e0190db16e0190da16e0190da16d0190df1760190ce1700180db1700180da1700180da16f0180ce16e0180db16e0180da16e0180da16d0180df1760ee0ce16e0170db16e0170da16e0170da16d0170de1750080ce17401c0db17401c0da17401c0da17301c0ce17201c0db17201c0da17201c0da17101c0ce17001c0db17001c0da17001c0da16f01c0ce16e01c0db16e01c0da16e01c0da16d01c0ce1720130db1720130da1720130da1710130ce1700130db1700130da1700130da16f0130ce16e0130db16e0130da16e0130da16d0130ce17001b0db17001b0da17001b0da16f01b0ce16e01b0db16e01b0da16e01b0da16d01b0ce16e01a0db16e01a0da16e01a0da16d01a0dd16c0070dd16b0ed0ce16a0dc0db16a0dc0da16a0dc0da1690dc0ce1680de0db1680de0da1680de0da1670de0cc15b0ec05a15b0ec0ca1660e20c91660e20571660e20571650e20d91640df0581630dc0551620eb0621610e30611610e30551610e30551600e30d515f0de0cc15e0e605a15e0e60cd15b0e60cc15b0e605a15b0e605a15a0e60c815d0e40c715d0e405515d0e405515c0e40cd15b0e50cc15b0e505a15b0e505a15a0e50cb1560ea0591550ea0d71510dd0651510dd0631510dd0651590dd0631500dd0cb1580e80591570e80cc1560e80cb1560e80591560e80591550e80cc1560e70cb1560e70591560e70591550e70d71540db0651540db0631540db0d81540db0631530db0d71510db0651510db0631510db0631500db05b1520db0d71510e00651510e00631510e00631500e005d14e0e105c14e0e105614e0e105614f0e10d614e0e90c414d0df03e14c0dc03d14b0de05114a0dd0481490db0b51480db03e1400d40ae1400d403f1400d403f13f0d40d41470cf03d1460da03d1450d903e1440d30ae1440d303f1440d303f1430d303e1400d30ae1400d304c1400d303f1400d30491400d303d1400d303f13f0d304913f0d303d13f0d303d1420d30d31410cd03e1400d50ae1400d503f1400d503f13f0d50ae13a0d004c13a0d003d13a0d003d1380d004d13e0d80b413d0cc0ae13c0d204c13c0d203d13c0d203d13b0d20ae13a0d204c13a0d203d13a0d203d1380d204513a0d10c613a0d10c513a0d10ae13a0d104c13a0d103d13a0d10ae1390d104c1390d103d1390d103d1380d10bf1370d10c01360d70501350d60531340ca0331330cf0d21320ce0271310cd02e1300cc0d112f0cb02c12e0ca0d012d0c90cf12c0c80cd12b0a70cc12b0a705a12b0a705a12a0a70cc1290a60cb1290a60591290a60591280a60ca1270aa0c91270aa0571270aa0571260aa0c81250a80c71250a80551250a80551240a80b311409a0be11409a05311409a0ae11309a04c11309a03d11309a05310c09a03d12309a03d12209a03d11209a0bd1100c703f1090ba0491090ba03d1090ba03d1210ba0c411f0c60b71030af0c41200a20c411f0a20c411f0c503e1170a70ae1170a703f1170a703f1150a704511e0b90b211e0b903e11e0b903e11d0b90c311c0ad0c311b0ad0c211a0c40c11190c30c11190c20b31180a50be1180a50531180a50c01170a50ae1170a504c1170a50bf1170a503d1170a50531160a503d1150a50b31140a50be1140a50531140a50ae1130a504c1130a503d1130a505310c0a503d1120a50b31140bb0be1140bb0531140bb0ae1130bb04c1130bb03d1130bb05310c0bb03d1120bb0b30fb0b80450fa0b80bd1110a00bd1100a00bd1100c10bc1030c00bc1030b703f10f0b704910f0b703d10f0b705310e0b703d10d0b705310c0b703d10b0b70bb10a0ab03a0ff09e0ae1090a604c1090a603d1090a603d1080a60b50fd09d0ba1070bc0b91070bc03c1070bc0481070bc0481060bc03c1050bc0b81040bf0b71030aa0531020aa0b61010a903a1000a403a0ff0a403a0ff09c0b50fe0a30b50fd0a30b50fd09b0b40fc0a80b30fb0bd0450fa0bd0b20fa0bd03e0fa0bd03e0f90bd0510f80be0b10f80be0b00f70be0af0f70be0400f70be0400f60be0ad0f50ba0ac0f50ba0a40ec0af0ab0ec0af0aa0f40ae0a90f30b90a80f30b90a60f20ad0a70f10ad0a60f10ad0280f00b80270ef0b80350ee0b70340ee0b70a50ed0ac0a40ec0aa0380eb0aa0390ea0a80a00e50b60a30e90b50a30e80b50a20e70b30a10e70b30290e70b30290e60b30a00e50b409f0e40b209e0e40b20260e40b20260e30b209d0e20b109c0e10b009b0e00af0950df0ae09a0de0a70990de0a70900de0a70900dd0a70980dc0ad0920db0ac0980da0ab0970d90a60960d90a608f0d90a608f0d80a60950d70aa0940d60aa0930d50a90920d40a80910d30a808e0d20a208e0d10a208d0d00a108c0cf0a008c0ce0a008b0cd09f08a0cc09e0890cb09d08a0cc09c0890cb09b0210ca0990820c90960880c909601d0c909601d0c80960870c70950860c70950160c70950160c60950210c50970200c50970160c50970160c40970160c30980810bc08d0220bc08d0170bc08d0170bb08d0850b90940140b90940840c208f0190c108f0830c00930230bf0920810be08c0220be08c0170be08c0170bd08c0820bc08c0810bc08c0220bc08c0170bc08c0170bb08c0810bc08e0220bc08e0170bc08e0170bb08e0800ba08e07f0b909107d0b408a07c0b408a0160b408a0160b308a01e0b809007d0b708907c0b70890160b70890160b608907d0b408907c0b408907e0b40890160b40890160b30890160b508b07d0b408b07c0b408b0160b408b0160b308b0780af08807b0b208707b0b10860780b00850780af0850780af0840790ad0830790ae0820790ad0820790ad0810780a803407a0ac02f0780a308006c09e01406c09c01606c09e01606c09e01506c09c07f0780a40260780a306d0790a50770790aa07e0790ab0250790aa0250790a70710790aa07106c0a007d06c09f07d0780a90760780a80720790a706f0790a607c0790a507506c0a101906c09c01906c09e01906c09c01806c09e01806c09e0170780a40320780a30320780a307b06c0a201c06c0a101c06c09c01c06c09e01c06c0a101306c09c01306c09e01306c0a001306c09f01306c09c01b06c09e01b06c09e01a06c09d07a06c09d07906c09c07807709b02a07509803007609a03307509902607509802607509802d06d09507707409707607409607206e09607206f09002c07309507506d09507507209407407109300807009207306f09101f06f09001f06f09002906a08f02606a08e06d06708e06d06a08d06e06708d06e06808b07106608b07106808c07006608c07006608b06f06a08906c06a08a02806a08902806b08906806a08906806708906806708806806608406b06b08706906a08706906708706906708606906608506a06608406a06908406606808406606608406606608306606908206706808206706608206706608106706c07e05906c08004506c07f04506c07e04506c07e05a06c07c05b06c07c05006c07d05106c07c05106c07c05d06b07b06406a07b06406707b06406707a06406b07906506a07906506707906506707806506907706206807706206607706206607606206907506306807506306607506306607406306306e05c06206d05906106d05905506d05905506c05906407304506307204506306e04506207104506107104505507104505507004505506f04506206d04506106d04505506d04505506c04506306e05f06206d05a06106d05a05506d05a05506c05a05d06205b05c06205b05706205b05606205b05606105b06006905005606b05005f06606005e06606005406606005406506006006a04406006904406006904f05f06805205e06805205406805205406705205f06605205e06605205406605205406505205f06606105e06606105406606105406506105d06405105c06405105606405105606305105d06205105c06205105606205105606105105d06205d05c06205d05606205d05606105d05005b05c04705905904705805904706004505006004505005f04503f05f04504705e04505005b04505205d04505105d04504705d04504705c04505205904505105904504705904504705804505005b05f04f05a05a04705905a04705805a04e05705e04105205b04a05205b04805205b04805305b04d05505004b05505004105205004c05705004b05604404b05504404b05504f04a05204f04105405104a05405104105205104a05205104805205104805305104105205d04a05205d04605105804505004d03b04f05704404f05604304e05503d04d04104204c05404104b05303904a04503904904503804805003804804f03704704e02804604d02704504d03604404303504304103404304103204204c02a04104b03104004a03004004a02f03f04002e03e04902d03d04802d03c04802c03b04702b03a04601503904202503804102403703f02303603f02103203b02003203b01603203b01603503b01603103b02103403d02003403d02203403d01603403d01603303d02103203d02003203d01603203d01603103d02103203c02003203c01603203c01603103c01f03003e01e02f03e01802e03901c02a03501b02a03501202a03501202903501302d03801c02c03701b02c03701202c03701202b03701c02a03701b02a03701202a03701202903701c02a03601b02a03601202a03601202903601a02803601202703a00f02603100f02203001102502f01102402e00f02302600f02202600f02202d00e01e02c00e02102b01002002a00e01f01f00e01e01f00e01e02901001d01e00f01c02800e01b02700d01902400b01101400a01101400801101400801001400b01301600a01301600801301600801201600b01101600a01101600801101600801001600b01101500a01101500801101500801001500d01a02300d01902300d01902200c01802100800d02000b01501900a01501900801501900801401900b01301900a01301900801301900801201900b01101900a01101900801101900801001900b01301800a01301800801301800801201800b01101800a01101800801101800801001800b01101700a01101700801101700801001700b01701c00a01701c00801701c00801601c00b01501c00a01501c00801501c00801401c00b01301c00a01301c00801301c00801201c00b01101c00a01101c00801101c00801001c00b01501300a01501300801501300801401300b01301300a01301300801301300801201300b01101300a01101300801101300801001300b01301b00a01301b00801301b00801201b00b01101b00a01101b00801101b00801001b00b01101a00a01101a00801101a00801001a00900f01f00800e01e00800d01e00800d01d00700801200500a01100600c00900600a01000600c01000600c00f00500b00600500a00600500a00e00700900d00700800d00700800c00600600b00600700a00600600a006006005004005004000004005003003003002002002000001001001000000 >>> (36*i)) &&& 68719476735
def smallData (i : Nat) := (0x55600000001558000000055600000002634000000098d00000002634000000055600000001558000000055600000001e34000000078d00000001e34000000056600000001598000000056600000002e140000000b8500000002e14000000095600000002558000000095600000002e140000000b8500000002e14000000055600000001558000000055600000002e140000000b8500000002e14000000055600000001558000000055600000002614000000098500000002614000000055600000001558000000055600000001e14000000078500000001e14000000076600000001d98000000076600000002e540000000b9500000002e54000000095e00000002578000000095e00000002e540000000b9500000002e54000000076600000001d98000000076600000002e340000000b8d00000002e34000000056600000001598000000056600000002e340000000b8d00000002e34000000095e00000002578000000095e00000002e340000000b8d00000002e34000000055e00000001578000000055e00000002e340000000b8d00000002e34000000055e00000001578000000055e00000002634000000098d00000002634000000095600000002558000000095600000002e340000000b8d00000002e34000000075600000001d58000000075600000002e340000000b8d00000002e34000000075600000001d58000000075600000002634000000098d00000002634000000076600000001d98000000076600000002e140000000b8500000002e14000000095e00000002578000000095e00000002e140000000b8500000002e14000000035e00000000d78000000035e00000002e140000000b8500000002e14000000035600000000d58000000035600000002e140000000b8500000002e14000000074e00000001d38000000074e00000002e140000000b8500000002e14000000054e00000001538000000054e00000002e140000000b8500000002e14000000034e00000000d38000000034e00000002614000000098500000002614000000034e00000000d38000000034e00000001e14000000078500000001e14000000034e00000000d38000000034e00000001614000000058500000001614000000036600000000d98000000036600000002e140000000b8500000002e14000000055e00000001578000000055e00000002e140000000b8500000002e14000000055e00000001578000000055e00000002614000000098500000002614000000035e00000000d78000000035e00000002614000000098500000002614000000075600000001d58000000075600000002e140000000b8500000002e14000000075600000001d58000000075600000002614000000098500000002614000000035600000000d58000000035600000002614000000098500000002614000000035600000000d58000000035600000001e14000000078500000001e14000000094e00000002538000000094e00000002e140000000b8500000002e14000000074e00000001d38000000074e00000002614000000098500000002614000000054e00000001538000000054e00000002614000000098500000002614000000054e00000001538000000054e00000001e14000000078500000001e140000000 >>> (252*i)) &&& 7237005577332262213973186563042994240829374041602535252466099000494570602495
def fromKey (n : Nat) : Nat :=
  let x := largeData (n%8192)
  smallData (n >>> 13) + pairData0 (x%4096) +
    (pairData1 ((x >>> 12)%4096) <<< 84) + (pairData2 (x >>> 24) <<< 168)
def fromKeys : Nat → Nat → List Nat
| 0, _ => []
| k+1, x => fromKey (x%2097152) :: fromKeys k (x >>> 21)
def codes2111 := fromKeys 140 0xb0240181202c092060490b0250181282c0960604b0b0260181302c09a0604d0b0270181382c09e0604f0b0280181402c0a2060510b0290181482c0a8060540b02a8181542c0ac060560b02c0181602c0b2060590b00b0180582c030060180b00d0180682c0360601b0b00e0180702c03a0601d0b00f0180782c03e0601f0b0100180802c042060210b0120180902c04a060250b0130180982c04e060270b0140180a02c052060290b0150180a82c0560602b0b0160180b02c05a0602d0b0180180c02c062060310b0190180c82c066060330b01a0180d02c06a060350b01b0180d82c06e060370b01c0180e02c072060390b01d0180e82c0760603b0b01e0180f02c07a0603d0b01f0180f82c07e0603f0b0200181002c082060410800a010050200200401008008810044200120400908005010028200160400b080060100302001a0400d0800781003c2000c040060800381001c20010040080400180000c1000400002040000000001000200001
def codes2112 := fromKeys 140 0x120768803b4481dc200ee12072880394481cc200e61207388039c481a8200d41206a880354481ac200d61206b88035c481a0200d012069080348481a6200d31206408032048192200c91206588032c48198200cc120670803384819e200cf080608103042018e040c71105f0782f84417e1e0bf1105e8782f4441781e0bc0505c8082e414174020ba0505b0082d81416e020b7040560002b010168000b4040588002c41016a000b50d054868254341481a0a30d0528682983414e1a0960d04b868260341321a09a0d04d8682703413a1a09e0d04f868280341421a0a20c0498602383011e180900c04886024830100180820c0418602103010a180810c04306021c30110180890c04506022c301181808d0b0358181ac2c0d80606c0b0368181b42c0dc0606e0b02f81817c2c0c0060600b0308181842c0c4060620b03181818c2c0c8060640b0328181942c0cc060660b0210181082c086060430b0220181102c08a060450b0230181182c08e06047
def codes2113 := fromKeys 140 0x1b0b80b85c06c2f02e1781b0b40b85a06c2d22e1691b0ba8b85d46c2ec2e1761b0bb8b85dc6c2da2e16d1b0b58b85ac6c2d82e16c140a389851c5028426142140a189850c5028826144140a289851450282261411409f0984f85027e2613f140a00985002825c0e12e0a0978384bc282600e1300a09b0384d82826e0e1370a09c0384e0282720e1390b0948184a42c2540612a0b0958184ac2c228061140b08a8184542c22e061170b08e0184702c230061180b08c8184642c2340611a0b08d81846c2c23a0611d0b08f0184782c23e0611f0b09181848c2c248061240b0928184942c244061220b0890184482c1e4060f20b0798183cc2c1e8060f40b07a8183d42c1ee060f70b07c0183e02c1f2060f90b07d0183e82c1f6060fb0b07e0183f02c1fa060fd120788803c4481de200ef120780803c0481b2200d91206d080368481b6200db12070080380481ba200dd1206f080378481c4200e21207188038c481d4200ea120758803ac481d8200ec
def codes2114 := fromKeys 140 0x40dd0006e810378001bc040df0006f81037e001bf040e000070010382001c1040ee000770103ba001dd040ef000778103be001df040eb80075c103b0001d8040ec80076410394001ca040e580072c10398001cc040e68007341039c001ce040e780073c103a4001d2040e980074c103a8001d4040ea800754783623a1b11e0d68e86b4783543a1aa1e0d58e86ac783583a1ac1e0d98e86cc7835c3a1ae1e0d78e86bc783603a1b01c0cf0d06787032a341951c0cd0d0668703383419c1c0c98d064c7034c341a61c0d18d068c70348341a41c0d28d069470344341a21c0cb0d06587032e341971c0cc0d066070332341991c0c68d06347031c3418e1c0c78d063c70320341901c0c88d064470324341921c0c50d0628703163418b1c0c60d0630702fc3417e1c0bf8d05fc70300341801c0c18d060c70302341811c0c20d061070304341821c0c28d06147030c341861c0c38d061c70310341881c0c48d0624702fa3417d1c0bd8d05ec702f83417c
def codes2115 := fromKeys 140 0xa1270389382849e0e24f0a128838944284a40e2520a12983894c284a00e2500a120038900284860e2430a1220389102848a0e2450a1208389042847a0e23d0a11f0388f82846a0e2350a12383891c284900e2480a124838924284940e24a0a13c0389e0284f20e2792111490889484446422242110f9088708443a422192110c10886c8042e40210201061008348041c4020f2010a9008588042240212201099008507c4143e20b0b1020188102c40a062050b1030188182c40e062070b0fd8187ec2c3f8061fc0b0fc0187e02c3f2061f90b0fe8187f42c3fc061fe0b0ff8187fc2c400062000b0fd0187e82c40206201110f90787c8143ca021e5050f3008798143d0021e8050f0808784143c4021e2050f180878c143c8021e4050f48087a4143d6021eb050f60087b0103b4001da040ed80076c1038e001c7040eb00075810386001c3040e20007101038a001c5040e300071810384001c2040da0006d01036c001b6040db8006dc10372001b9
def codes2116 := fromKeys 140 0x1b17d8b8bec6c5f82e2fc191738b0b9c645c82c2e4181700a8b80605c22a2e1181710a8b88605be2a2df181630a8b18605902a2c8181648a8b24605942a2ca181658a8b2c605982a2cc1816c8a8b64605b42a2da1816d8a8b6c6059c2a2ce181588a8ac4605682a2b41815a8a8ad4605762a2bb1815e0a8af06057c2a2be1815f8a8afc605802a2c0181610a8b08605862a2c3181620a8b106055c2a2ae25155128aa09054e482a623151110a888c546442a323152110a908c54a442a52314d110a688c5364429b2314e110a708c52e442972314c110a608c532442992314f110a788c53e4429f23150110a808c542442a10a1150388a8284560e22b0a1160388b02845a0e22d0a1178388bc2850a0e2850a13d0389e8284f60e27b0a13e0389f0284fa0e27d0a13f0389f8284fe0e27f0a140038a00285020e2810a13183898c284ca0e2650a133038998284ce0e2670a1358389ac284da0e26d0a1370389b8284de0e26f0a1380389c0284e20e271
def codes2117 := fromKeys 140 0x1e1a58e8d2c786983a34c1e1a68e8d347869c3a34e1e1a78e8d3c786a03a3501e1a88e8d44786a43a3521e1a98e8d4c786a83a3541e1aa8e8d54786ac3a3561e1ab8e8d5c786b03a3581e1ac8e8d64786b43a35a1e1be0e8df0786b83a35c1e1990e8cc8786663a3331c1950d0ca8706563432b1c1960d0cb07065a3432d1b1940b8ca06c6522e3291b1920b8c906c64a2e3251b1930b8c986c64e2e3271b18e8b8c746c63e2e31f1b1900b8c806c6182e30c1b1868b8c346c61c2e30e1b1878b8c3c6c6202e3101b18b0b8c586c62e2e3171b18d0b8c686c6362e31b1b1890b8c486c6262e3131b18a0b8c506c62a2e3151b17f8b8bfc6c6002e3001b1808b8c046c6062e3031b1820b8c106c60a2e3051b1830b8c186c5d62e2eb1b1760b8bb06c5da2e2ed1b1838b8c1c6c6102e3081b1848b8c246c6142e30a1b1778b8bbc6c5e02e2f01b1788b8bc46c5e42e2f21b17a0b8bd06c5ea2e2f51b17b0b8bd86c5ee2e2f71b17c8b8be46c5f42e2fa
def codes2118 := fromKeys 115 0xe8e2c787183a38c1e1c68e8e347871c3a38e1e1c78e8e3c787203a3901e1c88e8e44787263a3931e1ca0e8e507872a3a3951e1be8e8df4786ba3a35d1e1af0e8d78786be3a35f1e1b00e8d80786c43a3621e1b18e8d8c786c83a3641e1b28e8d94786cc3a3661e1b38e8d9c786d03a3681e1b48e8da4786d43a36a1e1b58e8dac786d83a36c1e1b68e8db4786dc3a36e1e1b78e8dbc786e03a3701e1b88e8dc4786e43a3721e1ba0e8dd0786ea3a3751e1bb0e8dd8786ee3a3771e19a0e8cd07866a3a3351e19b0e8cd87866e3a3371e19c0e8ce0786723a3391e19d0e8ce8786763a33b1e19e0e8cf07867a3a33d1e19f0e8cf87867e3a33f1e1a00e8d00786823a3411e1a10e8d08786863a3431e1a20e8d107868a3a3451e1a30e8d18786903a3481e1a48e8d24786943a34a
def codes2119 := fromKeys 21 0x3c39a1d1cd0f0dfc746fe3c3821d1c10f0de4746f23c37a1d1bd0f0e5c7472e3c3981d1cc0f0e64747323c3891d1c48f0e28747143c38b
def Codes := (((codes2111 ++ codes2112) ++ (codes2113 ++ codes2114)) ++ ((codes2115 ++ codes2116) ++ (codes2117 ++ (codes2118 ++ codes2119))))
end DiffWalk.Cat
namespace J.Cut.Projected.Batch2
open DiffWalk.Cat
def part0 := fromKeys 4 0x18000080000200000
def part1 := fromKeys 2 0x400a02004
def part2 : List Nat := []
def part3 := fromKeys 16 0x200a8100500802604012020088100400801e0400e02006810030080160400a020048100200800e04006
def part4 : List Nat := []
def part5 := fromKeys 90 0xc0de0606e030368181b00c0d60606a030348181a00c0ce06066030328181900c0c606062030308181800c0be0605e0302e8181700c0b60605a0302c8181600c0ae060560302a8181500c0a606052030288181400c09e0604e030268181300c0960604a030248181200c08e06046030228181100c08606042030208181000c07e0603e0301e8180f00c0760603a0301c8180e00c06e060360301a8180d00c06606032030188180c00c05e0602e030168180b00c0560602a030148180a00c04e06026030128180900c04606022030108180800c03e0601e0300e8180700c0360601a0300c8180600c02e06016
def part6 := fromKeys 4 0x40018200081000208000
def part7 := fromKeys 2 0x1400a0a004
def part8 : List Nat := []
def part9 := fromKeys 2 0x180e20c070
def part10 := fromKeys 14 0x1c0fe0e07e0703e8381f01c0f60e07a0703c8381e01c0ee0e0760703a8381d01c0e60e072
def part11 : List Nat := []
def part12 := fromKeys 16 0x800a8400502002610012080088400402001e1000e08006840030200161000a080048400202000e10006
def part13 : List Nat := []
def part14 := fromKeys 2 0x240e212070
def part15 := fromKeys 14 0x280fe1407e0a03e8501f0280f61407a0a03c8501e0280ee140760a03a8501d0280e614072
def part16 : List Nat := []
def part17 := fromKeys 90 0x2c0de1606e0b0368581b02c0d61606a0b0348581a02c0ce160660b0328581902c0c6160620b0308581802c0be1605e0b02e8581702c0b61605a0b02c8581602c0ae160560b02a8581502c0a6160520b0288581402c09e1604e0b0268581302c0961604a0b0248581202c08e160460b0228581102c086160420b0208581002c07e1603e0b01e8580f02c0761603a0b01c8580e02c06e160360b01a8580d02c066160320b0188580c02c05e1602e0b0168580b02c0561602a0b0148580a02c04e160260b0128580902c046160220b0108580802c03e1601e0b00e8580702c0361601a0b00c8580602c02e16016
def part18 : List Nat := []
def part19 : List Nat := []
def part20 : List Nat := []
def part21 : List Nat := []
def part22 : List Nat := []
def part23 : List Nat := []
def part24 : List Nat := []
def part25 : List Nat := []
def part26 : List Nat := []
def part27 : List Nat := []
def part28 : List Nat := []
def part29 : List Nat := []
def part30 := fromKeys 20 0xc04986024830122180900c0478602383011a1808c0c04586022830112180880c0438602183010a180840c0418602083010218080
def part31 := fromKeys 22 0x341521a0a80d0538682983414a1a0a40d051868288341421a0a00d04f8682783413a1a09c0d04d868268341321a0980d04b8682583412a1a094
def part32 := fromKeys 2 0x381561c0aa
def part33 : List Nat := []
def part34 := fromKeys 10 0x16a000b4000598002c800162000b0000578002b80015a000ac
def part35 := fromKeys 6 0x4176020ba0105c8082e00416e020b6
def part36 := fromKeys 4 0xf05f8782f83c17a1e0bc
def part37 := fromKeys 8 0x20638103180818a040c40206181030808182040c0
def part38 := fromKeys 42 0x401e2200f0100778803b8401da200ec100758803a8401d2200e810073880398401ca200e410071880388401c2200e01006f880378401ba200dc1006d880368401b2200d81006b880358401aa200d410069880348401a2200d0100678803384019a200cc1006588032840192200c8
def part39 := fromKeys 60 0x30968184b00c2560612a030948184a00c24e06126030928184900c24606122030908184800c23e0611e0308e8184700c2360611a0308c8184600c22e061160308a8184500c22606112030888184400c21e0610e030868184300c2160610a030848184200c20e06106030828184100c20606102030808184000c1fe060fe0307e8183f00c1f6060fa0307c8183e00c1ee060f60307a8183d00c1e6060f2
def part40 := fromKeys 10 0x1016a080b4040598202c810162080b0040578202b81015a080ac
def part41 := fromKeys 6 0x141760a0ba0505c8282e01416e0a0b6
def part42 := fromKeys 4 0x1105f8882f84417a220bc
def part43 : List Nat := []
def part44 := fromKeys 16 0x709e8384f01c2760e13a0709c8384e01c26e0e1360709a8384d01c2660e132070988384c01c25e0e12e
def part45 : List Nat := []
def part46 := fromKeys 8 0x80638403182018a100c40806184030820182100c0
def part47 := fromKeys 42 0x481e2240f0120778903b8481da240ec120758903a8481d2240e812073890398481ca240e412071890388481c2240e01206f890378481ba240dc1206d890368481b2240d81206b890358481aa240d412069890348481a2240d0120678903384819a240cc1206589032848192240c8
def part48 : List Nat := []
def part49 := fromKeys 16 0xa09e8504f0282761413a0a09c8504e02826e141360a09a8504d028266141320a0988504c02825e1412e
def part50 := fromKeys 10 0x4c28e26146130a28985104c28626142130a08985004c27e2613e
def part51 := fromKeys 60 0xb0968584b02c2561612a0b0948584a02c24e161260b0928584902c246161220b0908584802c23e1611e0b08e8584702c2361611a0b08c8584602c22e161160b08a8584502c226161120b0888584402c21e1610e0b0868584302c2161610a0b0848584202c20e161060b0828584102c206161020b0808584002c1fe160fe0b07e8583f02c1f6160fa0b07c8583e02c1ee160f60b07a8583d02c1e6160f2
def part52 : List Nat := []
def part53 := fromKeys 10 0x5028e28146140a28a05105028628142140a08a05005027e2813e
def part54 := fromKeys 22 0x542ba2a15c150ad8a8568542b22a158150ab8a8558542aa2a154150a98a8548542a22a150150a78a85385429a2a14c150a58a8528542922a148
def part55 := fromKeys 10 0x582ce2c166160b28b0590582c62c162160b08b0580582be2c15e
def part56 := fromKeys 18 0x5c2f22e178170bb8b85d85c2ea2e174170b98b85c85c2e22e170170b78b85b85c2da2e16c170b58b85a85c2d22e168
def part57 := fromKeys 22 0x602ba3015c180ad8c0568602b230158180ab8c0558602aa30154180a98c0548602a230150180a78c05386029a3014c180a58c05286029230148
def part58 := fromKeys 10 0x642ce32166190b28c8590642c632162190b08c8580642be3215e
def part59 := fromKeys 48 0x1a0d48d06a06834e341a61a0d28d069068346341a21a0d08d06806833e3419e1a0ce8d0670683363419a1a0cc8d06606832e341961a0ca8d065068326341921a0c88d06406831e3418e1a0c68d0630683163418a1a0c48d06206830e341861a0c28d061068306341821a0c08d0600682fe3417e1a0be8d05f0682f63417a
def part60 := fromKeys 18 0x6c2f2361781b0bb8d85d86c2ea361741b0b98d85c86c2e2361701b0b78d85b86c2da3616c1b0b58d85a86c2d236168
def part61 := fromKeys 48 0x1c0d48e06a07034e381a61c0d28e069070346381a21c0d08e06807033e3819e1c0ce8e0670703363819a1c0cc8e06607032e381961c0ca8e065070326381921c0c88e06407031e3818e1c0c68e0630703163818a1c0c48e06207030e381861c0c28e061070306381821c0c08e0600702fe3817e1c0be8e05f0702f63817a
def part62 := fromKeys 10 0x743663a1b21d0d88e86c07435e3a1ae1d0d68e86b0743563a1aa
def part63 := fromKeys 10 0x783663c1b21e0d88f06c07835e3c1ae1e0d68f06b0783563c1aa
def part64 := fromKeys 44 0xef800778003ba001dc000ed800768003b2001d8000eb800758003aa001d4000e9800748003a2001d0000e78007380039a001cc000e580072800392001c8000e38007180038a001c4000e180070800382001c0000df8006f80037a001bc000dd8006e800372001b8000db8006d80036a001b4
def part65 := fromKeys 14 0x43da021ec010f58087a8043d2021e8010f3808798043ca021e4010f1808788043c2021e0
def part66 := fromKeys 10 0x3c3ee1e1f60f0fa8787d03c3e61e1f20f0f88787c03c3de1e1ee
def part67 : List Nat := []
def part68 : List Nat := []
def part69 := fromKeys 18 0xc41206208031038188180c40a06204031018188080c40206200030ff8187f80c3fa061fc030fd8187e80c3f2061f8
def part70 := fromKeys 44 0x40ef820778103ba081dc040ed820768103b2081d8040eb820758103aa081d4040e9820748103a2081d0040e78207381039a081cc040e582072810392081c8040e38207181038a081c4040e182070810382081c0040df8206f81037a081bc040dd8206e810372081b8040db8206d81036a081b4
def part71 := fromKeys 14 0x143da0a1ec050f58287a8143d20a1e8050f3828798143ca0a1e4050f1828788143c20a1e0
def part72 := fromKeys 10 0x443ee221f6110fa8887d0443e6221f2110f88887c0443de221ee
def part73 := fromKeys 2 0x7c4163e20a
def part74 := fromKeys 12 0x2010b9008588042a40214201099008488042240210201079008388041a4020c
def part75 := fromKeys 18 0x8445242228211139088988444a422242111190888884442422202110f9088788443a4221c2110d9088688443242218
def part76 : List Nat := []
def part77 := fromKeys 108 0x714a838a501c5260e29207148838a401c51e0e28e07146838a301c5160e28a07144838a201c50e0e28607142838a101c5060e28207140838a001c4fe0e27e0713e8389f01c4f60e27a0713c8389e01c4ee0e2760713a8389d01c4e60e272071388389c01c4de0e26e071368389b01c4d60e26a071348389a01c4ce0e266071328389901c4c60e262071308389801c4be0e25e0712e8389701c4b60e25a0712c8389601c4ae0e2560712a8389501c4a60e252071288389401c49e0e24e071268389301c4960e24a071248389201c48e0e246071228389101c4860e242071208389001c47e0e23e0711e8388f01c4760e23a0711c8388e01c46e0e2360711a8388d01c4660e232071188388c01c45e0e22e071168388b01c4560e22a
def part78 := fromKeys 16 0x22152910a9088546442a222150910a808853e4429e2214e910a70885364429a2214c910a608852e44296
def part79 : List Nat := []
def part80 : List Nat := []
def part81 : List Nat := []
def part82 := fromKeys 108 0xa14a850a5028526142920a148850a402851e1428e0a146850a30285161428a0a144850a202850e142860a142850a1028506142820a140850a00284fe1427e0a13e8509f0284f61427a0a13c8509e0284ee142760a13a8509d0284e6142720a1388509c0284de1426e0a1368509b0284d61426a0a1348509a0284ce142660a132850990284c6142620a130850980284be1425e0a12e850970284b61425a0a12c850960284ae142560a12a850950284a6142520a1288509402849e1424e0a126850930284961424a0a1248509202848e142460a12285091028486142420a1208509002847e1423e0a11e8508f0284761423a0a11c8508e02846e142360a11a8508d028466142320a1188508c02845e1422e0a1168508b0284561422a
def part83 : List Nat := []
def part84 := fromKeys 18 0x2c412162080b1038588182c40a162040b1018588082c402162000b0ff8587f82c3fa161fc0b0fd8587e82c3f2161f8
def part85 := fromKeys 16 0x23152918a908c546462a223150918a808c53e4629e2314e918a708c5364629a2314c918a608c52e46296
def part86 : List Nat := []
def part87 := fromKeys 2 0x9054e482a6
def part88 := fromKeys 6 0x9455a4a2ac25155928aa8945524a2a8
def part89 : List Nat := []
def part90 := fromKeys 54 0x545c62a2e2151708a8b80545be2a2de1516e8a8b70545b62a2da1516c8a8b60545ae2a2d61516a8a8b50545a62a2d2151688a8b405459e2a2ce151668a8b30545962a2ca151648a8b205458e2a2c6151628a8b10545862a2c2151608a8b005457e2a2be1515e8a8af0545762a2ba1515c8a8ae05456e2a2b61515a8a8ad0545662a2b2151588a8ac05455e2a2ae
def part91 := fromKeys 6 0x585d22c2e8161738b0b98585ca2c2e4
def part92 := fromKeys 64 0x171948b8ca05c64e2e326171928b8c905c6462e322171908b8c805c63e2e31e1718e8b8c705c6362e31a1718c8b8c605c62e2e3161718a8b8c505c6262e312171888b8c405c61e2e30e171868b8c305c6162e30a171848b8c205c60e2e306171828b8c105c6062e302171808b8c005c5fe2e2fe1717e8b8bf05c5f62e2fa1717c8b8be05c5ee2e2f61717a8b8bd05c5e62e2f2171788b8bc05c5de2e2ee171768b8bb05c5d62e2ea
def part93 := fromKeys 54 0x605c6302e2181708c0b80605be302de1816e8c0b70605b6302da1816c8c0b60605ae302d61816a8c0b50605a6302d2181688c0b406059e302ce181668c0b3060596302ca181648c0b206058e302c6181628c0b1060586302c2181608c0b006057e302be1815e8c0af060576302ba1815c8c0ae06056e302b61815a8c0ad060566302b2181588c0ac06055e302ae
def part94 := fromKeys 6 0x645d2322e8191738c8b98645ca322e4
def part95 := fromKeys 8 0x1a1988d0cc06865e3432e1a1968d0cb0686563432a
def part96 := fromKeys 64 0x1b1948d8ca06c64e363261b1928d8c906c646363221b1908d8c806c63e3631e1b18e8d8c706c6363631a1b18c8d8c606c62e363161b18a8d8c506c626363121b1888d8c406c61e3630e1b1868d8c306c6163630a1b1848d8c206c60e363061b1828d8c106c606363021b1808d8c006c5fe362fe1b17e8d8bf06c5f6362fa1b17c8d8be06c5ee362f61b17a8d8bd06c5e6362f21b1788d8bc06c5de362ee1b1768d8bb06c5d6362ea
def part97 := fromKeys 8 0x1c1988e0cc07065e3832e1c1968e0cb0706563832a
def part98 := fromKeys 106 0x747363a39a1d1cc8e8e607472e3a3961d1ca8e8e50747263a3921d1c88e8e407471e3a38e1d1c68e8e30747163a38a1d1c48e8e207470e3a3861d1c28e8e10747063a3821d1c08e8e00746fe3a37e1d1be8e8df0746f63a37a1d1bc8e8de0746ee3a3761d1ba8e8dd0746e63a3721d1b88e8dc0746de3a36e1d1b68e8db0746d63a36a1d1b48e8da0746ce3a3661d1b28e8d90746c63a3621d1b08e8d80746be3a35e1d1ae8e8d70746b63a35a1d1ac8e8d60746ae3a3561d1aa8e8d50746a63a3521d1a88e8d407469e3a34e1d1a68e8d30746963a34a1d1a48e8d207468e3a3461d1a28e8d10746863a3421d1a08e8d007467e3a33e1d19e8e8cf0746763a33a1d19c8e8ce07466e3a3361d19a8e8cd0746663a332
def part99 := fromKeys 106 0x787363c39a1e1cc8f0e607872e3c3961e1ca8f0e50787263c3921e1c88f0e407871e3c38e1e1c68f0e30787163c38a1e1c48f0e207870e3c3861e1c28f0e10787063c3821e1c08f0e00786fe3c37e1e1be8f0df0786f63c37a1e1bc8f0de0786ee3c3761e1ba8f0dd0786e63c3721e1b88f0dc0786de3c36e1e1b68f0db0786d63c36a1e1b48f0da0786ce3c3661e1b28f0d90786c63c3621e1b08f0d80786be3c35e1e1ae8f0d70786b63c35a1e1ac8f0d60786ae3c3561e1aa8f0d50786a63c3521e1a88f0d407869e3c34e1e1a68f0d30786963c34a1e1a48f0d207868e3c3461e1a28f0d10786863c3421e1a08f0d007867e3c33e1e19e8f0cf0786763c33a1e19c8f0ce07866e3c3361e19a8f0cd0786663c332
def groups : List (List Nat) := [part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,part14,part15,part16,part17,part18,part19,part20,part21,part22,part23,part24,part25,part26,part27,part28,part29,part30,part31,part32,part33,part34,part35,part36,part37,part38,part39,part40,part41,part42,part43,part44,part45,part46,part47,part48,part49,part50,part51,part52,part53,part54,part55,part56,part57,part58,part59,part60,part61,part62,part63,part64,part65,part66,part67,part68,part69,part70,part71,part72,part73,part74,part75,part76,part77,part78,part79,part80,part81,part82,part83,part84,part85,part86,part87,part88,part89,part90,part91,part92,part93,part94,part95,part96,part97,part98,part99]
def candidates : List Nat := groups.flatten
end J.Cut.Projected.Batch2
namespace DiffWalk.Orbit
open DiffWalk.Cat
def dict : Tree := (.fork (.fork (.fork (.leaf codes2111) (.leaf codes2112)) (.fork (.leaf codes2113) (.leaf codes2114))) (.fork (.fork (.leaf codes2115) (.leaf codes2116)) (.fork (.leaf codes2117) (.fork (.leaf codes2118) (.leaf codes2119)))))
theorem eqCodes : dict.items = Codes := by rfl
theorem prove {L W : List Nat} (h : check dict L W = true) : Covers Codes L := by
  rw [← eqCodes]
  exact sound h
def relData0 (i : Nat) := (0x11b1800000000000000044474142c60000000000000001112b163210000000000000000b1844570220000000000000002b842081b18000000000000000445703b0a000000000000000023a50050728000000000000000054ac142b80000000000000001032b11d40800000000000000076204046b80000000000000001031d0889580000000000000002858c10ac6000000000000000110ec08195800000000000000028570394a00000000000000001ca5000a8e800000000000000008b94221ca00000000000000001563163050000000000000000b1828045d80000000000000000851d0ec0880000000000000008e908109ca000000000000000014ec0e5088000000000000000729084ac840000000000000002561101195800000000000000028474045ca0000000000000000151d042ae000000000000000040bb0474a00000000000000001d85015c210000000000000000ae044206b80000000000000001035c12b44000000000000000095a204aca0000000000000000256500888e800000000000000008d8c222b80000000000000001036300ab18000000000000000443940463a0000000000000000231d163408000000000000000b1a0410a560000000000000000a0ec163088000000000000000b1908205ca0000000000000000155c163280000000000000000b19401423a0000000000000000232b088b180000000000000004458c109d8000000000000000084ec00a76000000000000000021394142560000000000000000a12b00aae000000000000000040b94205d80000000000000000855c00a95800000000000000028394029ca000000000000000014e511d05000000000000000076028474220000000000000001d84215c408000000000000000ae2043b01400000000000000023a0a15c440000000000000000ae2204ad02000000000000000256810e505000000000000000072828395020000000000000001ca810ec2100000000000000008e844570140000000000000002b80a12b05000000000000000095828570a00000000000000002b85012b0880000000000000009590858d100000000000000002c688 >>> (102*i)) &&& 5070602400912917605986812821503
def relData1 (i : Nat) := (0x3505a8000000000000001a845cd42318000000000000006a4352e05a80000000000000017045cb8b110000000000000005c588ae4c4200000000000000171702ba3408000000000000005d1a06e2988000000000000001704e1b91118000000000000005c446b50a16000000000000001aa0ccd4b110000000000000006a588ae0cc400000000000000171614d4a620000000000000006a138754446000000000000001a911ab82318000000000000005c4352e21a800000000000000170463b9a220000000000000005c2347540c6000000000000001a9113d58310000000000000006a604ee09c2000000000000001714c4b98508000000000000005c620ee8c8400000000000000174611b8c418000000000000005cc286e2838000000000000001702e2b9a840000000000000005ca322e41980000000000000017050bb93808000000000000005c9c0756888000000000000001a88d1d4b810000000000000006a9887509c2000000000000001a94c4d58508000000000000006a620f53106000000000000001ab0a1d53108000000000000006a5c0b52838000000000000001a82e2d5a840000000000000006aa32354e02000000000000001aa701b814e0000000000000005c0a7354606000000000000001aa119d5a300000000000000006a634356604000000000000001aa819d4b0a0000000000000006a198ae40c600000000000000171113b98310000000000000005c604ee50b000000000000000173310b99880000000000000005ca162e654000000000000000171898b91818000000000000005c8466e68c0000000000000001718d0b99810000000000000005ca066e2c2800000000000000170662b90858000000000000005c842ee650800000000000000170899d542c0000000000000006acc4356620000000000000001aa858b98850000000000000005ca02f56214000000000000001aa80bd59110000000000000006a606ae850600000000000000174099d61418000000000000006b0266e508600000000000000173111b8c610000000000000005cd086e303400000000000000173222ba22c0000000000000005d0b42e518200000000000000173501b940c8000000000000005ccc0ae70a000000000000000173850ba1680000000000000005d1162e29c0000000000000001714e0ba3280000000000000005d1942e853000000000000000174298ba2608000000000000005d1306e8990000000000000001744c8d54218000000000000006ac44758886000000000000001ac0d1d4c610000000000000006ad08755182000000000000001ab501d61680000000000000006b1163529c0000000000000001a94e0d54058000000000000006ac42b58530000000000000001ac298b94058000000000000005cc42ae70140000000000000017380ad63088000000000000006b190b58832000000000000001ac2c2d62640000000000000006b132358584000000000000001ac419d4c0d0000000000000006ac88b58c84000000000000001ac611d622c0000000000000006b0b4357084000000000000001ab811d5c050000000000000006ae02b58982000000000000001ac4c1d540c8000000000000006acc0b57102000000000000001ab881d5c280000000000000006ae14358ca0000000000000001ac650d63408000000000000006b1a0758d10000000000000001ac688 >>> (102*i)) &&& 5070602400912917605986812821503
def relData2 (i : Nat) := (0xb98508000000000000005c620f56142000000000000001a9883d416a0000000000000006a1172e05a80000000000000017045cd42318000000000000006a435352988000000000000001a84e1d43508000000000000006a5a1354446000000000000001a911aba3408000000000000005d1a0752c44000000000000001a9622b8a620000000000000005c138750a16000000000000001aa0ccb83508000000000000005c5a12e44460000000000000017111ab93108000000000000005c5c0ae21a800000000000000170463b82318000000000000005c435356888000000000000001a88d1b98310000000000000005c604ee40c600000000000000171113d53060000000000000006a1c2b509c2000000000000001a94c4d43310000000000000006a585354630000000000000001aa318d4a0e0000000000000006a0b8ae6888000000000000001708d1ba3210000000000000005d1846e4c180000000000000017070ab940c8000000000000005ccc0ae09c2000000000000001714c4b83310000000000000005c585354c42000000000000001a9702d4b810000000000000006a988754e02000000000000001aa701b918c0000000000000005c8c62e41980000000000000017050bb8a0e0000000000000005c0b8ae4e0200000000000000172701b814e0000000000000005c0a72e662000000000000000172858b9a300000000000000005c6342e460600000000000000172119ba22c0000000000000005d0b42e660400000000000000172819b8b0a0000000000000005c198b560c4000000000000001a9813d50318000000000000006a444ee654000000000000000171898d5a300000000000000006a634354606000000000000001aa119d4b0a0000000000000006a198ae650800000000000000170899b90858000000000000005c842f54216000000000000001aa10bd59880000000000000006aa16358506000000000000001ac099ba1418000000000000005d026756444000000000000001a981ad59810000000000000006aa06756214000000000000001aa80bb98850000000000000005ca02f52d40000000000000001a96a0d62218000000000000006b034753026000000000000001ab062d54218000000000000006ac44757084000000000000001ab811d61680000000000000006b1163529c0000000000000001a94e0d54058000000000000006ac42b58530000000000000001ac298d622c0000000000000006b0b42e303400000000000000173222b8c098000000000000005cc18ae70a000000000000000173850b94218000000000000005cc446e858400000000000000174419b942c0000000000000005ccc42e708400000000000000173811ba1680000000000000005d1162e29c0000000000000001714e0ba3280000000000000005d1942e8982000000000000001744c1ba14c0000000000000005d0a62e8990000000000000001744c8b94058000000000000005cc42ae70140000000000000017380ad63088000000000000006b190b550b0000000000000001ab310d620c8000000000000006b0b0b58990000000000000001ac4c8d61610000000000000006b106753034000000000000001ab222d63210000000000000006b184757022000000000000001ab842d5c050000000000000006ae02b58982000000000000001ac4c1d540c8000000000000006acc0b57102000000000000001ab881d5c280000000000000006ae14358d02000000000000001ac681d63280000000000000006b194358d10000000000000001ac688 >>> (102*i)) &&& 5070602400912917605986812821503
def relData3 (i : Nat) := (0xc4352800000000000000605ab3111560000000000000018b0acc588a80000000000000060a1af1614a000000000000001818abcc550800000000000000666a13086a60000000000000019405dd2b280000000000000006959431113a000000000000001832acc604e800000000000000610aaf066a80000000000000019085dc454e000000000000000660ab3162a80000000000000019086bc684e000000000000000680aaf322c400000000000000191a23ccd1100000000000000066688b10d58000000000000001886acd01a9800000000000000654173435300000000000000019d2a0cc1aa000000000000000642973310d40000000000000018ba14cec0880000000000000068e90b3b084000000000000001a3a11c0b52800000000000000605a97306540000000000000018aa1cc5d0a0000000000000006621ab3a604000000000000001a2a19d296100000000000000069506742e8400000000000000195621cea10800000000000000686b0b262980000000000000019094bd2a0c800000000000000694b0b462a200000000000000195843d10ac800000000000000654c0f282960000000000000019414bd1d0880000000000000067610b3829400000000000000194a0bd150c800000000000000674c0b394140000000000000019ca0aca50580000000000000067052b40d520000000000000018d684cea8400000000000000068ab234a982000000000000001a54c1d2b40800000000000000695a07409d20000000000000018d4c4d185480000000000000063620f475020000000000000019d881d2a6400000000000000069532356142000000000000001a9883d5c408000000000000006ae20754e02000000000000001aa701d62608000000000000006b130754630000000000000001aa318d59880000000000000006aa16356a10000000000000001aa8c8d4b500000000000000006a5a83529c0000000000000001a94e0d2b44000000000000000695a2358530000000000000001ac298d542c0000000000000006acc4358990000000000000001ac4c8d5c440000000000000006ae223570a0000000000000001ab850d63440000000000000006b1a2358ca0000000000000001ac650 >>> (102*i)) &&& 5070602400912917605986812821503
def relSet (i : Nat) := (0x3b1a2d153465393d30625f25364150113e615e162e0620123a384a273e63532530556016365240273b3157333a4d37112e2a5c133439433c3b0b36153464303d30635325364d38113e5560162e1403123a5340273e625f2530615e1636374a273b305d333a414f112e29411334334d3c390220332c465a222c605c1639035b10315f2539325459371c465a221a441e261c465a3132545936325e51221a22471a313432261a22472a1c2e371c3f565319395d03333b5c581b3e56533a2c5755223d322f303e4256033d312e062c5b41163c55523b3b5a5700391c0110030c021b305653013056533a3842562d3747482d2736110a3159173934322f38324c54371c5755221a4014261c575531324c543627361105271134293542562d2711340734312e35325846221a163e1a313c3b261a163e2a1c2d4f1c3347482d30565309305552212f222b182f2a1e0e27492d2e271e2d2e28514a152b0921342d2a4e1628333033283330152a2f350e2a2f352f260b4d27285130152b054c322d502b182c4f4b312a2f492f2a4e492f2f162a182f29140e0b2f080a0b2f190a02032d04284a40150b2f19052e4645302b4b05342d29441628393933283939152a3e2c0e2a3e2c2f261a432702030304284a39150b2f08052b490a322d482a182c4742312e463e300b242c010b252c01010200002e4541302e4441300b242c03020303032a3e3f2f0b252c03020e03032a433f2f293f3d0d01000121293f3d0a010100000100020007000200293f3d2d07010000263d3c1a263c3b2c253b3a1424113915253a0926243913152705362e270a362e0b0c062d0b0c0c2d02032d0702030307020e03072635331a03000200030100002634322c251f311424213015020c040c020c042b02040d23252b2326243311151e2011181e211c2a1c201018222d2a0f222927111c071c2a1e1313180a000d000a0c00001e11122a1e2d2a0f1c2e2b0f1e2927111c2a28111e2d2a271913071c191307261c2e2b271a20101c1a2010261910120e1e2927251a071c0e1c2a28251a071c13191012131c130718232f0d29230c2c06222e2b0f222a28111c10122a210c2c061e2e2b0f1c2d2a0f1e2a28111c292711212f0d291f2729281e2e2b271f2729031920101c192010261c2d2a27202729031a13071c1a1307261f2c180b1b2b090a19071c0e1e2a28251d2816241a10120e1c2927251b2816241a10121319071c13150c1f1e16061c2214261111150c1a1f14211111150c1a1e1421111d180a261c1a03200e191c030e130e25161325241a12231a15120b2318100e22160f0c1a15102421140f061d101a1c030e1903200e0e0711110d011b120e0710110e21100f0d061d100e07100f04020d001512151e171f0f2316141222170f0917040c0101040c0121040c0120141d131115120d1f1411131115120d1e1411131d181e191c1319171604020d1b131b0b1a1101020911010200040c011912170d15121a0918040c0117101916160f120d15101805140f1402100e1013110d1506120e1007110e11070f0d1402100e10070f04000d00040c00000c090e0c0c090f0c0b090f0c0b090e0d0b090e0c02060202020e040302030403050e04030206020b0b0d0a0a0503040300000d00000c0000040202090402020204020909040101080401010108070707080707060905080509080805060403040502020206030403050101010400000003000000020202020201010100000000 >>> (32*i)) &&& 4294967295
def relKey (n : Nat) : Nat :=
  let x := relSet (n%2048)
  ((n >>> 11) <<< 162) + relData0 (x%256) + (relData1 ((x >>> 8)%256) <<< 18) +
    (relData2 ((x >>> 16)%256) <<< 39) + (relData3 (x >>> 24) <<< 60)
def relKeys : Nat → Nat → List Nat
| 0, _ => []
| k+1, x => relKey (x%67108864) :: relKeys k (x >>> 26)
end DiffWalk.Orbit
namespace DiffWalk.Orbit
open DiffWalk.Cat J.Cut.Projected.Batch2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x0 : Covers Codes part0 := prove (W := relKeys 4 0x600000100000000000008000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x1 : Covers Codes part1 := prove (W := relKeys 2 0x70008004001) (by decide +kernel)
theorem pass2x2 : Covers Codes part2 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x3 : Covers Codes part3 := prove (W := relKeys 16 0x1f0020078000007001c02400601a000007000000e000000400501000000480000140000058000018000002000000a0000030000) (by decide +kernel)
theorem pass2x4 : Covers Codes part4 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x5 : Covers Codes part5 := prove (W := relKeys 90 0x16804007200001e8000082000022800012c00b049002c11c00b045002c03200000e80000420000128000052000016800006200001a80001380110460044188010046003c21000d06c00001b800006a00381c000007200001d000006800341d800007800001e800007c00001f8000080000020800008400002180000880000228000000800000a000004800001a000008800002a0000200000088000024000009800002800000a800002c00000b800003000000c800003400000d800003800000e800003c00000f80000400000108000043003010400c0440000118000048000012800004c000013800005000001480000540000158000057002c15400b058000016800005c00001780000600000188000064000019800004700281a000004700241a8000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x6 : Covers Codes part6 := prove (W := relKeys 4 0x70000014000001000000c000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x7 : Covers Codes part7 := prove (W := relKeys 2 0x60008000001) (by decide +kernel)
theorem pass2x8 : Covers Codes part8 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x9 : Covers Codes part9 := prove (W := relKeys 2 0x14004c028012) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x10 : Covers Codes part10 := prove (W := relKeys 14 0x47007c11801b047007811801d062007005a01c04e006c1a801a0460064118018047005c1a0016084005411c014) (by decide +kernel)
theorem pass2x11 : Covers Codes part11 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x12 : Covers Codes part12 := prove (W := relKeys 16 0x1e002007c000006001c02000601b000007400000f0000000005011000004c000015000005c000019000002400000b0000034000) (by decide +kernel)
theorem pass2x13 : Covers Codes part13 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x14 : Covers Codes part14 := prove (W := relKeys 2 0x15004c02c012) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x15 : Covers Codes part15 := prove (W := relKeys 14 0x46007c11c01b046007811c01d063007005e01c04f006c1ac01a047006411c018046005c1a40160850054118014) (by decide +kernel)
theorem pass2x16 : Covers Codes part16 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x17 : Covers Codes part17 := prove (W := relKeys 90 0x17804007600001f8000086000023800012800b048002c11800b044002c03600000f80000460000138000056000017800006600001b800013c011047004418c010047003c21400d06d00001bc00006b00381c400007300001d400006900341dc00007900001ec00007d00001fc000081000020c000085000021c000089000022c000001800000e000005800001e000009800002e000021000008c000025000009c00002900000ac00002d00000bc00003100000cc00003500000dc00003900000ec00003d00000fc000041000010c000042003010000c045000011c000049000012c00004d000013c000051000014c000055000015c000056002c15000b059000016c00005d000017c000061000018c000065000019c00004600281a400004600241ac000) (by decide +kernel)
theorem pass2x18 : Covers Codes part18 := by rintro _ ⟨⟩
theorem pass2x19 : Covers Codes part19 := by rintro _ ⟨⟩
theorem pass2x20 : Covers Codes part20 := by rintro _ ⟨⟩
theorem pass2x21 : Covers Codes part21 := by rintro _ ⟨⟩
theorem pass2x22 : Covers Codes part22 := by rintro _ ⟨⟩
theorem pass2x23 : Covers Codes part23 := by rintro _ ⟨⟩
theorem pass2x24 : Covers Codes part24 := by rintro _ ⟨⟩
theorem pass2x25 : Covers Codes part25 := by rintro _ ⟨⟩
theorem pass2x26 : Covers Codes part26 := by rintro _ ⟨⟩
theorem pass2x27 : Covers Codes part27 := by rintro _ ⟨⟩
theorem pass2x28 : Covers Codes part28 := by rintro _ ⟨⟩
theorem pass2x29 : Covers Codes part29 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x30 : Covers Codes part30 := prove (W := relKeys 20 0x3780000ca00003380000d200003580000da0000248000096000026800009e00002880000a600002a80000ae00002d80000ba00002f80000c200002c80000c6000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x31 : Covers Codes part31 := prove (W := relKeys 22 0x4b80000de004045800011a000047800012600004880000e200003980000ea00003b80000f200003d80000fa00003f8000102000041800010a000043800011200004a80000da004) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x32 : Covers Codes part32 := prove (W := relKeys 2 0x4b800c12a003) (by decide +kernel)
theorem pass2x33 : Covers Codes part33 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x34 : Covers Codes part34 := prove (W := relKeys 10 0x4c800014200000a009c01802604e80000280250140090000023014008814a000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x35 : Covers Codes part35 := prove (W := relKeys 6 0x50800c16200005a800013a003054800015a000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x36 : Covers Codes part36 := prove (W := relKeys 4 0x60800018a00005e8000172000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x37 : Covers Codes part37 := prove (W := relKeys 8 0x64800015a00400900ac07802a01f00a416a0040668000020028) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x38 : Covers Codes part38 := prove (W := relKeys 42 0x1a4000059000018400022200008a8000001000002400001100000900d01820330828000212000086800018a033006400002100001f00c803900005480c402900000c40001620300104000049000014400017a02f07a80001f200007e800020200007480001da00001e00b81e200006880001aa00000800b41b200006e800017202c07080001ca000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x39 : Covers Codes part39 := prove (W := relKeys 60 0x4241081290420524000151000056400020200303640cc11804103640000e100003a40000d1000054810011803f03c40000f900004040001290000424000111000046400012100004c400016203e04e400014100003240f40c9000002400c10403804500e012803705500d80c103c02240ec11c03a04000e412c03804400dc15003704200e412403804600dc15803704300e011c03804800dc15c03601c400007900002040000890000244000099000028400011c03502a40000b100002e40000c1000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x40 : Covers Codes part40 := prove (W := relKeys 10 0x4d800014600000b012001c04704f800002c0460150114004044015010c14e000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x41 : Covers Codes part41 := prove (W := relKeys 6 0x51800c16600005b800013e003055800015e000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x42 : Covers Codes part42 := prove (W := relKeys 4 0x61800018e00005f8000176000) (by decide +kernel)
theorem pass2x43 : Covers Codes part43 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x44 : Covers Codes part44 := prove (W := relKeys 16 0x59401016d00405d401017d004058400016900005c400017900005e4128185004063401019500405f41241810000624000191000) (by decide +kernel)
theorem pass2x45 : Covers Codes part45 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x46 : Covers Codes part46 := prove (W := relKeys 8 0x65800015e004008013807c04d01e013016e004067800002404b) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x47 : Covers Codes part47 := prove (W := relKeys 42 0x1b400005d000019400022600008b8000005000003400001500000801481860330838000216000087800018e033007400002500001e014403d00005580c402d00000d4000166030011400004d000015400017e02f07b80001f600007f800020600007580001de00001f01401e600006980001ae000009013c1b600006f800017602c07180001ce000) (by decide +kernel)
theorem pass2x48 : Covers Codes part48 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x49 : Covers Codes part49 := prove (W := relKeys 16 0x58401016900405c4010179004059400016d00005d400017d00005f4150181004062401019100405e414c1850000634000195000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x50 : Covers Codes part50 := prove (W := relKeys 10 0x7640001b500306e40001c100007240001d100006c400019900006840001a9000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x51 : Covers Codes part51 := prove (W := relKeys 60 0x43410812d0420534000155000057400020600303740cc11c05c03740000e500003b40000d5000055810011c05b03d40000fd000041400012d0000434000115000047400012500004d400016603e04f400014500003340f40cd000003400c100058044016012c05705401580c503c02340ec11805a0410164128058045015c1540570430164120058047015c15c0570420160118058049015c15805601d400007d000021400008d000025400009d000029400011805502b40000b500002f40000c5000) (by decide +kernel)
theorem pass2x52 : Covers Codes part52 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x53 : Covers Codes part53 := prove (W := relKeys 10 0x7740001b100306f40001c500007340001d500006d400019d00006940001ad000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x54 : Covers Codes part54 := prove (W := relKeys 22 0x4f01b405e06f06301bc12d06e04701b40dd06c04341ac1a406504a41a811806903641a010906708501981ac06503141900cd063046018808d05d03041840c9060047017c08905e) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x55 : Covers Codes part55 := prove (W := relKeys 10 0x1501d418e07406181d018a07306081cc17e07205d81c817a07105c81c402c070) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x56 : Covers Codes part56 := prove (W := relKeys 18 0x5681ec22100007e4000201000082400002c07a01501e418e07806181e022900005f81dc17607707c40001e100007a400016a0760844000219000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x57 : Covers Codes part57 := prove (W := relKeys 22 0x4e01b405a06f06201bc12908704601b40d908604242141a006504b421011c069037420c10d08208401981a806503042040c9080047018808907c03141fc0cd07e046017c08d07d) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x58 : Covers Codes part58 := prove (W := relKeys 10 0x1401d418a08b060822c18e08a061822817a08905c822417e08805d8220028070) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x59 : Covers Codes part59 := prove (W := relKeys 48 0x88408415a08f089423810300003ac0000f300003ec0000e3000035c00c0df003049c00c12b00007b4234113000043c00c11b000030c0000cb000034c0000db000048c0001e9020042c000093000026c0000a300002ac0000b300002ec00007b000020c00008b000006c00002300000ac00003300000ec00004b000016c000043000014c00006300001ac000073000004c000003000002c00016a08c) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x60 : Covers Codes part60 := prove (W := relKeys 18 0x57824c22500007f4000205000083400002807a01401e418a092060824822d00005e824417209107d40001e500007b400016e090085400021d000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x61 : Covers Codes part61 := prove (W := relKeys 48 0x89408415e095088423810700003bc0000f700003fc0000e7000034c00c0db003048c00c12f00007a4234117000042c00c11f000031c0000cf000035c0000df000049c0001ed020043c000097000027c0000a700002bc0000b700002fc00007f000021c00008f000007c00002700000bc00003700000fc00004f000017c000047000015c00006700001bc000077000005c000007000003c00016e094) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x62 : Covers Codes part62 := prove (W := relKeys 10 0x52c00017700305cc00013300004ec00014300005ac000153000056c000163000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x63 : Covers Codes part63 := prove (W := relKeys 10 0x53c00017300305dc00013700004fc00014700005bc000157000057c000167000) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x64 : Covers Codes part64 := prove (W := relKeys 44 0x78c0001eb00007cc0001fb0000162000060800072c0001d3000076c00004880005ec000183000062c000193000007027002c09b066c0001a300006ac0001b300006ec0001c300005b8268166099014200002880000c20000388000102000020800080c00020b000084c00021b0000578260223000055826022b000000200000409700220000108000150258018800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x65 : Covers Codes part65 := prove (W := relKeys 14 0x7028006880001c20001db09f01e20000a080001422780a880002c20000808000222000090800026200000409d) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x66 : Covers Codes part66 := prove (W := relKeys 10 0x5f828c1760a302e200c17e0a205d82880b880006182881860a1063828818e0a1) (by decide +kernel)
theorem pass2x67 : Covers Codes part67 := by rintro _ ⟨⟩
theorem pass2x68 : Covers Codes part68 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x69 : Covers Codes part69 := prove (W := relKeys 18 0x5f429c17d0a60442000118800048200012880005f429417d0a403020000d080003620000e080003a200010080004220000c880003c20000f8800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x70 : Covers Codes part70 := prove (W := relKeys 44 0x79c0001ef00007dc0001ff0000172000064800073c0001d7000077c00004c80005fc000187000063c00019700000602ac0280aa067c0001a700006bc0001b700006fc0001c700005a8268162099015200002c80000d200003c8000112000024800081c00020f000085c00021f0000568260227000054826022f00000120000000a9003200001480001402a001c800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x71 : Covers Codes part71 := prove (W := relKeys 14 0x602b406c80001d20001df09f01f20000a480001522780ac80002d2000084800023200009480002720000000ac) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x72 : Covers Codes part72 := prove (W := relKeys 10 0x5e828c1720a302f200c17a0a205c82880bc80006082881820a1062828818a0a1) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x73 : Covers Codes part73 := prove (W := relKeys 2 0x4c2000134800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x74 : Covers Codes part74 := prove (W := relKeys 12 0x592000148800053200013880004f200014080005120001608000542000154800056200015c800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x75 : Covers Codes part75 := prove (W := relKeys 18 0x6320001808b305922b81888b2062200018080006120001488b005a22c414c8b005f20001788af05d200017880005a20001608ae05c200016c800) (by decide +kernel)
theorem pass2x76 : Covers Codes part76 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x77 : Covers Codes part77 := prove (W := relKeys 108 0x4b032c1000ca05403240268b500ba2d400e8b3044032401e8b3001a2cc0168b3030435007e8b3021a2cc08e8b301da2bc0c10d3024a0000c90d204703440890d0014a00005a800018a00006a80001ca00007a800020a00008a8000642000198800015233c2210ce07b43341140cb041032c1540cc000a00000a800004a00001a800008a0001280c900aa00011c0cb043032c15c0cc00ca00003a800010a0001200c9012a0001240cb04203281580c9011a2d404e8b500da2cc1180c900fa2cc22c8b304603200c90c704703180890c507a43102250c308220002108000862000200800088200022880004703080548c103643001a080006a20001b080006e20000d90bf07820001e880007c20001c88be07620001f8800077c2f41c880007420001df0bc04242ec1290ba04602e41090b804a42dc1180b607020002048b308922bc20c8b508522d421c8b5026a0001908b4028a0000aa80002ca0000ba800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x78 : Covers Codes part78 := prove (W := relKeys 16 0x44a00011a800048a00012a800030a0000ca800034a0000da80008943580fa800040a00010a800038a0000ea80003ca0001ed0d5) (by decide +kernel)
theorem pass2x79 : Covers Codes part79 := by rintro _ ⟨⟩
theorem pass2x80 : Covers Codes part80 := by rintro _ ⟨⟩
theorem pass2x81 : Covers Codes part81 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x82 : Covers Codes part82 := prove (W := relKeys 108 0x4a03801040df05503780228b500aa2d400a8b3045037801a8b3000a2cc0128b3031435007a8b3020a2cc08a8b301ca2bc0c50d3025a0000cd0d2046039008d0d0015a00005e800019a00006e80001da00007e800021a00008e800065200019c800014233c2250e307a43881100e004003801500e1001a00000e800005a00001e800009a00012c0de00ba0001180e004203801580e100da00003e800011a0001240de013a0001200e0043037c15c0de010a2d404a8b500ca2cc11c0de00ea2cc2288b304703740cd0c7046037008d0c507b436c2210da08320002148000872000204800089200022c80004603640508c103743001a480006b20001b480006f20000dd0bf07920001ec80007d20001cc8be07720001fc800076c2f41cc80007520001db0bc04342ec12d0ba047036010d0b804b42dc11c0d707120002008b308822bc2088b508422d42188b5027a0001948b4029a0000ae80002da0000be800) (by decide +kernel)
theorem pass2x83 : Covers Codes part83 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x84 : Covers Codes part84 := prove (W := relKeys 18 0x5e43981790e5045200011c800049200012c80005e42941790a403120000d480003720000e480003b200010480004320000cc80003d20000fc800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x85 : Covers Codes part85 := prove (W := relKeys 16 0x45a00011e800049a00012e800031a0000ce800035a0000de80008843a00fe800041a00010e800039a0000ee80003da0001e90e7) (by decide +kernel)
theorem pass2x86 : Covers Codes part86 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x87 : Covers Codes part87 := prove (W := relKeys 2 0x4da000132800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x88 : Covers Codes part88 := prove (W := relKeys 6 0x5a23a813680306223a413e80004ca00c13a800) (by decide +kernel)
theorem pass2x89 : Covers Codes part89 := by rintro _ ⟨⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x90 : Covers Codes part90 := prove (W := relKeys 54 0x4343f41fa800080a00020a80007ca00019e8b304703f012d0fb06aa0001b280006ea00011c0fa06803e405e0f608403e018c0f6063a2cc1a80f704f03d81968b3061a2bc1a280003743d41c2800072a0001d2800076a0001e280002343d01ea80002e23cc14a800054a00015a80003143c816280005aa00017280003343c417a800060a0002140f006b03b81880ef04e03bc1180ef062a00019280006903b805a0ed066a0001180ec02e23ac142800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x91 : Covers Codes part91 := prove (W := relKeys 6 0x87a404216900086a0000b88ff02e23f8212800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x92 : Covers Codes part92 := prove (W := relKeys 64 0x5860001698000506000149800054600015980002e243821a803088443412980004c600005490c04e600021690b03860000e9800063842400410a03c60000f980003060000c980003460000d9800061842410180004260001118000466000121800087a420051800016600006180001a60000898000246000099800028600017e10702a60000b180002e6000176107007041822280008aa00000180000260002129020046000019800008600002980002e241403180000e600004180001260001df10401c600007980002060001e9103) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x93 : Covers Codes part93 := prove (W := relKeys 54 0x4243f41fe800081a00020e80007da00019a8b304604641290fb06ba0001b680006fa000118118069045c05a1140850458188114062a2cc1ac11504e04501928b3060a2bc1a680003643d41c6800073a0001d6800077a0001e680002243d01ee80002f23cc14e800055a00015e80003043c816680005ba00017680003243c417e800061a00021011306a044418c11204f044811c112063a000196800068044405e110067a00011c10f02f23ac146800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x94 : Covers Codes part94 := prove (W := relKeys 6 0x86a404212900087a0000bc8ff02f23f8216800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x95 : Covers Codes part95 := prove (W := relKeys 8 0x5d600c17d803061600c18d80305c60001798000606000189800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x96 : Covers Codes part96 := prove (W := relKeys 64 0x59600016d800051600014d800055600015d80002f243821e803089447412d80004d600005090c04f600021290b03960000ed800062842400011c03d60000fd80003160000cd80003560000dd800060842410580004360001158000476000125800086a420055800017600006580001b600008d800025600009d800029600017a10702b60000b580002f6000172107006046c22680008ba0000058000036000216902005600001d800009600002d80002f241403580000f600004580001360001db10401d600007d80002160001ed11a) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x97 : Covers Codes part97 := prove (W := relKeys 8 0x5c600c179803060600c18980305d600017d800061600018d800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x98 : Covers Codes part98 := prove (W := relKeys 106 0x29e00c09f80000be00003f800013e00021e92b0c0e0003138000c8e00015e12a0cce0003438000d4e0003638000dce0003838000e4e00000f800007e0001db1290bee00c166128015249c21a926019e00c07f8000548494077803023e0001df1240bce0001a9800014248c05f80001be000156122058e000173800060e000193800085a4841a380006ce0001c3800074e0001e380007ce000203800084e00022380008ce000243800094e00026380009ce0002838000a4e0002a380005884802b38000b0e0002d38000b8e0001a1800084a47c1b180006e60001c180007260001d180007660001e180007a60001f180007e60002018000826000211800086600022180008a6000003800004e00002380005b8478033800010e000053800018e000073800020e000093800028e0000b3800030e0000d3800038e0000f3800040e000113800048e000133800050e0001538000646000199800) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x99 : Covers Codes part99 := prove (W := relKeys 106 0x27e00c0a780000de000047800015e00021a9390c2e00031b8000cae00015a1380cee00034b8000d6e00036b8000dee00038b800001e000017800009e0001df1370bce00c16213601424d421e934017e00c08780005584cc06f803025e0001db1320bee0001ad80001524c406780001de00015213005ae00017b800062e00019b800084a4bc1ab80006ee0001cb800076e0001eb80007ee00020b800086e00022b80008ee00024b800096e00026b80009ee00028b8000a6e0002ab80005984b82bb8000b2e0002db8000bae0001a5800085a4b41b580006f60001c580007360001d580007760001e580007b60001f580007f60002058000836000215800087600022580008b600000b800006e00002b80005a84b003b800012e00005b80001ae00007b800022e00009b80002ae0000bb800032e0000db80003ae0000fb800042e00011b80004ae00013b800052e00015b800065600019d800) (by decide +kernel)
end DiffWalk.Orbit
namespace DiffWalk.Orbit
open DiffWalk.Cat
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem covered2 : Covers Codes J.Cut.Projected.Batch2.candidates := by
  unfold J.Cut.Projected.Batch2.candidates J.Cut.Projected.Batch2.groups
  refine joinGroups pass2x0 ?_
  refine joinGroups pass2x1 ?_
  refine joinGroups pass2x2 ?_
  refine joinGroups pass2x3 ?_
  refine joinGroups pass2x4 ?_
  refine joinGroups pass2x5 ?_
  refine joinGroups pass2x6 ?_
  refine joinGroups pass2x7 ?_
  refine joinGroups pass2x8 ?_
  refine joinGroups pass2x9 ?_
  refine joinGroups pass2x10 ?_
  refine joinGroups pass2x11 ?_
  refine joinGroups pass2x12 ?_
  refine joinGroups pass2x13 ?_
  refine joinGroups pass2x14 ?_
  refine joinGroups pass2x15 ?_
  refine joinGroups pass2x16 ?_
  refine joinGroups pass2x17 ?_
  refine joinGroups pass2x18 ?_
  refine joinGroups pass2x19 ?_
  refine joinGroups pass2x20 ?_
  refine joinGroups pass2x21 ?_
  refine joinGroups pass2x22 ?_
  refine joinGroups pass2x23 ?_
  refine joinGroups pass2x24 ?_
  refine joinGroups pass2x25 ?_
  refine joinGroups pass2x26 ?_
  refine joinGroups pass2x27 ?_
  refine joinGroups pass2x28 ?_
  refine joinGroups pass2x29 ?_
  refine joinGroups pass2x30 ?_
  refine joinGroups pass2x31 ?_
  refine joinGroups pass2x32 ?_
  refine joinGroups pass2x33 ?_
  refine joinGroups pass2x34 ?_
  refine joinGroups pass2x35 ?_
  refine joinGroups pass2x36 ?_
  refine joinGroups pass2x37 ?_
  refine joinGroups pass2x38 ?_
  refine joinGroups pass2x39 ?_
  refine joinGroups pass2x40 ?_
  refine joinGroups pass2x41 ?_
  refine joinGroups pass2x42 ?_
  refine joinGroups pass2x43 ?_
  refine joinGroups pass2x44 ?_
  refine joinGroups pass2x45 ?_
  refine joinGroups pass2x46 ?_
  refine joinGroups pass2x47 ?_
  refine joinGroups pass2x48 ?_
  refine joinGroups pass2x49 ?_
  refine joinGroups pass2x50 ?_
  refine joinGroups pass2x51 ?_
  refine joinGroups pass2x52 ?_
  refine joinGroups pass2x53 ?_
  refine joinGroups pass2x54 ?_
  refine joinGroups pass2x55 ?_
  refine joinGroups pass2x56 ?_
  refine joinGroups pass2x57 ?_
  refine joinGroups pass2x58 ?_
  refine joinGroups pass2x59 ?_
  refine joinGroups pass2x60 ?_
  refine joinGroups pass2x61 ?_
  refine joinGroups pass2x62 ?_
  refine joinGroups pass2x63 ?_
  refine joinGroups pass2x64 ?_
  refine joinGroups pass2x65 ?_
  refine joinGroups pass2x66 ?_
  refine joinGroups pass2x67 ?_
  refine joinGroups pass2x68 ?_
  refine joinGroups pass2x69 ?_
  refine joinGroups pass2x70 ?_
  refine joinGroups pass2x71 ?_
  refine joinGroups pass2x72 ?_
  refine joinGroups pass2x73 ?_
  refine joinGroups pass2x74 ?_
  refine joinGroups pass2x75 ?_
  refine joinGroups pass2x76 ?_
  refine joinGroups pass2x77 ?_
  refine joinGroups pass2x78 ?_
  refine joinGroups pass2x79 ?_
  refine joinGroups pass2x80 ?_
  refine joinGroups pass2x81 ?_
  refine joinGroups pass2x82 ?_
  refine joinGroups pass2x83 ?_
  refine joinGroups pass2x84 ?_
  refine joinGroups pass2x85 ?_
  refine joinGroups pass2x86 ?_
  refine joinGroups pass2x87 ?_
  refine joinGroups pass2x88 ?_
  refine joinGroups pass2x89 ?_
  refine joinGroups pass2x90 ?_
  refine joinGroups pass2x91 ?_
  refine joinGroups pass2x92 ?_
  refine joinGroups pass2x93 ?_
  refine joinGroups pass2x94 ?_
  refine joinGroups pass2x95 ?_
  refine joinGroups pass2x96 ?_
  refine joinGroups pass2x97 ?_
  refine joinGroups pass2x98 ?_
  refine joinGroups pass2x99 ?_
  intro x hx
  contradiction
end DiffWalk.Orbit

namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes0 : passes masks scene0 cmd0 part0 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes1 : passes masks scene1 cmd1 part1 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes2 : passes masks scene2 cmd2 part2 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes3 : passes masks scene3 cmd3 part3 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes4 : passes masks scene4 cmd4 part4 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes5 : passes masks scene5 cmd5 part5 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes6 : passes masks scene6 cmd6 part6 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes7 : passes masks scene7 cmd7 part7 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes8 : passes masks scene8 cmd8 part8 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes9 : passes masks scene9 cmd9 part9 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes10 : passes masks scene10 cmd10 part10 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes11 : passes masks scene11 cmd11 part11 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes12 : passes masks scene12 cmd12 part12 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes13 : passes masks scene13 cmd13 part13 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes14 : passes masks scene14 cmd14 part14 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes15 : passes masks scene15 cmd15 part15 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes16 : passes masks scene16 cmd16 part16 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes17 : passes masks scene17 cmd17 part17 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes18 : passes masks scene18 cmd18 part18 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes19 : passes masks scene19 cmd19 part19 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes20 : passes masks scene20 cmd20 part20 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes21 : passes masks scene21 cmd21 part21 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes22 : passes masks scene22 cmd22 part22 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes23 : passes masks scene23 cmd23 part23 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes24 : passes masks scene24 cmd24 part24 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes25 : passes masks scene25 cmd25 part25 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes26 : passes masks scene26 cmd26 part26 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes27 : passes masks scene27 cmd27 part27 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes28 : passes masks scene28 cmd28 part28 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes29 : passes masks scene29 cmd29 part29 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes30 : passes masks scene30 cmd30 part30 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes31 : passes masks scene31 cmd31 part31 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes32 : passes masks scene32 cmd32 part32 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes33 : passes masks scene33 cmd33 part33 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes34 : passes masks scene34 cmd34 part34 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes35 : passes masks scene35 cmd35 part35 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes36 : passes masks scene36 cmd36 part36 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes37 : passes masks scene37 cmd37 part37 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes38 : passes masks scene38 cmd38 part38 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes39 : passes masks scene39 cmd39 part39 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes40 : passes masks scene40 cmd40 part40 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes41 : passes masks scene41 cmd41 part41 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes42 : passes masks scene42 cmd42 part42 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes43 : passes masks scene43 cmd43 part43 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes44 : passes masks scene44 cmd44 part44 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes45 : passes masks scene45 cmd45 part45 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes46 : passes masks scene46 cmd46 part46 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes47 : passes masks scene47 cmd47 part47 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes48 : passes masks scene48 cmd48 part48 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes49 : passes masks scene49 cmd49 part49 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes50 : passes masks scene50 cmd50 part50 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes51 : passes masks scene51 cmd51 part51 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes52 : passes masks scene52 cmd52 part52 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes53 : passes masks scene53 cmd53 part53 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes54 : passes masks scene54 cmd54 part54 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes55 : passes masks scene55 cmd55 part55 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes56 : passes masks scene56 cmd56 part56 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes57 : passes masks scene57 cmd57 part57 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes58 : passes masks scene58 cmd58 part58 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes59 : passes masks scene59 cmd59 part59 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes60 : passes masks scene60 cmd60 part60 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes61 : passes masks scene61 cmd61 part61 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes62 : passes masks scene62 cmd62 part62 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes63 : passes masks scene63 cmd63 part63 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes64 : passes masks scene64 cmd64 part64 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes65 : passes masks scene65 cmd65 part65 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes66 : passes masks scene66 cmd66 part66 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes67 : passes masks scene67 cmd67 part67 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes68 : passes masks scene68 cmd68 part68 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes69 : passes masks scene69 cmd69 part69 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes70 : passes masks scene70 cmd70 part70 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes71 : passes masks scene71 cmd71 part71 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes72 : passes masks scene72 cmd72 part72 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes73 : passes masks scene73 cmd73 part73 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes74 : passes masks scene74 cmd74 part74 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes75 : passes masks scene75 cmd75 part75 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes76 : passes masks scene76 cmd76 part76 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes77 : passes masks scene77 cmd77 part77 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes78 : passes masks scene78 cmd78 part78 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes79 : passes masks scene79 cmd79 part79 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes80 : passes masks scene80 cmd80 part80 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes81 : passes masks scene81 cmd81 part81 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes82 : passes masks scene82 cmd82 part82 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes83 : passes masks scene83 cmd83 part83 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes84 : passes masks scene84 cmd84 part84 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes85 : passes masks scene85 cmd85 part85 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes86 : passes masks scene86 cmd86 part86 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes87 : passes masks scene87 cmd87 part87 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes88 : passes masks scene88 cmd88 part88 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes89 : passes masks scene89 cmd89 part89 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes90 : passes masks scene90 cmd90 part90 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes91 : passes masks scene91 cmd91 part91 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes92 : passes masks scene92 cmd92 part92 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes93 : passes masks scene93 cmd93 part93 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes94 : passes masks scene94 cmd94 part94 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes95 : passes masks scene95 cmd95 part95 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes96 : passes masks scene96 cmd96 part96 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes97 : passes masks scene97 cmd97 part97 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes98 : passes masks scene98 cmd98 part98 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes99 : passes masks scene99 cmd99 part99 = true := by decide +kernel
end J.Cut.Projected.Batch2

namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local
inductive Covered : List Scene → List (List Nat) → Prop where
  | nil : Covered [] []
  | cons {s : Scene} {cs gs : List Nat} {ss : List Scene} {gg : List (List Nat)} :
      passes masks s cs gs = true → Covered ss gg → Covered (s :: ss) (gs :: gg)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem Covered.hit {ss : List Scene} {gg : List (List Nat)} (h : Covered ss gg)
    (s : Scene) (hs : s ∈ ss) : ∃ gs ∈ gg, ∃ cs, passes masks s cs gs = true := by
  induction h with
  | nil => simp at hs
  | @cons x cs gs xs gg p _ ih =>
    rcases List.mem_cons.mp hs with eq | hx
    · subst s
      exact ⟨gs, List.mem_cons_self, cs, p⟩
    obtain ⟨w, hw, u⟩ := ih hx
    exact ⟨w, List.mem_cons_of_mem _ hw, u⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all_covered : Covered scenes groups :=
(.cons passes0 (.cons passes1 (.cons passes2 (.cons passes3 (.cons passes4 (.cons passes5 (.cons passes6 (.cons passes7 (.cons passes8 (.cons passes9 (.cons passes10 (.cons passes11 (.cons passes12 (.cons passes13 (.cons passes14 (.cons passes15 (.cons passes16 (.cons passes17 (.cons passes18 (.cons passes19 (.cons passes20 (.cons passes21 (.cons passes22 (.cons passes23 (.cons passes24 (.cons passes25 (.cons passes26 (.cons passes27 (.cons passes28 (.cons passes29 (.cons passes30 (.cons passes31 (.cons passes32 (.cons passes33 (.cons passes34 (.cons passes35 (.cons passes36 (.cons passes37 (.cons passes38 (.cons passes39 (.cons passes40 (.cons passes41 (.cons passes42 (.cons passes43 (.cons passes44 (.cons passes45 (.cons passes46 (.cons passes47 (.cons passes48 (.cons passes49 (.cons passes50 (.cons passes51 (.cons passes52 (.cons passes53 (.cons passes54 (.cons passes55 (.cons passes56 (.cons passes57 (.cons passes58 (.cons passes59 (.cons passes60 (.cons passes61 (.cons passes62 (.cons passes63 (.cons passes64 (.cons passes65 (.cons passes66 (.cons passes67 (.cons passes68 (.cons passes69 (.cons passes70 (.cons passes71 (.cons passes72 (.cons passes73 (.cons passes74 (.cons passes75 (.cons passes76 (.cons passes77 (.cons passes78 (.cons passes79 (.cons passes80 (.cons passes81 (.cons passes82 (.cons passes83 (.cons passes84 (.cons passes85 (.cons passes86 (.cons passes87 (.cons passes88 (.cons passes89 (.cons passes90 (.cons passes91 (.cons passes92 (.cons passes93 (.cons passes94 (.cons passes95 (.cons passes96 (.cons passes97 (.cons passes98 (.cons passes99 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end J.Cut.Projected.Batch2

namespace DiffWalk.Pruned
open Cat
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2beq (x y : Nat) : Nat.beq x y = (x == y) := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,beq_iff_eq]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2bit (x : Bool) (n : Nat) : (bif x then n else 0) = (if x then n else 0) := by
  cases x <;> rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2bits (f : Nat → Bool) :=
  (bif f 5 then 32 else 0) ||| ((bif f 4 then 16 else 0) |||
  ((bif f 3 then 8 else 0) ||| ((bif f 2 then 4 else 0) |||
  ((bif f 1 then 2 else 0) ||| ((bif f 0 then 1 else 0) ||| 0)))))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2bits_eq (f : Nat → Bool) : R2bits f = flags f 6 := by
  simp only [R2bits,R2bit]
  rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2owner (n e : Nat) :=
  R2bits (fun h => Nat.beq (col n h (e/7)) (e%7))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2owner_eq (n e : Nat) : R2owner n e = own n e := by
  simp only [R2owner,R2beq,R2bits_eq,own]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2uniqueness (n t : Nat) :=
  let p := fun i => Nat.beq (rank n 0 i) t
  let x := Nat.lor (bif p 6 then 64 else 0) (R2bits p)
  Nat.beq (Nat.land x (Nat.sub x 1)) 0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2uniqueness_eq (n t : Nat) : R2uniqueness n t =
    single (flags (fun i => rank n 0 i == t) 7) := by
  simp only [R2uniqueness,R2bit,R2beq,R2bits_eq]
  rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2or (a b e : Nat) : code (a ||| b) e = code a e ||| code b e := by
  unfold code
  rw [Nat.shiftRight_or_distrib]
  exact Nat.or_mod_two_pow (n := 7)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2and (a b e : Nat) : code (a &&& b) e = code a e &&& code b e := by
  unfold code
  rw [Nat.shiftRight_and_distrib]
  exact Nat.and_mod_two_pow (n := 7)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2xor (a b e : Nat) : code (a ^^^ b) e = code a e ^^^ code b e := by
  unfold code
  rw [Nat.shiftRight_xor_distrib]
  exact Nat.xor_mod_two_pow (n := 7)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2zero (e : Nat) : code 0 e = 0 := by simp [code]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2full (a e : Nat) : code a e &&& 127 = code a e :=
  Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) (by
    unfold code
    exact Nat.mod_lt _ (by decide : 0 < 128))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2at (v e p : Nat) (hv : v < 128) :
    code (v <<< (7*p)) e = if p = e then v else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold code
  have bits (x : Nat) : (x % 128).testBit i = (decide (i < 7) && x.testBit i) :=
    Nat.testBit_mod_two_pow x 7 i
  rw [bits,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  have out (j : Nat) (hj : 7 ≤ j) : v.testBit j = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide : 0 < 2) hj))
  by_cases he : p = e
  · subst p
    rw [if_pos rfl,Nat.add_sub_cancel_left]
    by_cases hi : i < 7
    · simp [hi]
    · simp [hi,out i (by omega)]
  · rw [if_neg he,Nat.zero_testBit]
    by_cases hi : i < 7
    · by_cases hp : 7 * p ≤ 7*e+i
      · rw [out _ (by omega)]; simp
      · simp [show ¬ (7*e+i ≥ 7*p) from hp]
    · simp [hi]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2row (n h : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let g := R2row n h f i
    bif Nat.ble (col n h i) 6 then
      Nat.lor g (Nat.shiftLeft (f i) (7*loc n h i))
    else g
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2row_eq (n h e : Nat) (f : Nat → Nat) (hf : ∀ i, f i < 128) (k : Nat) :
    code (R2row n h f k) e = if e/7 < k ∧ col n h (e/7) = e%7 then f (e/7) else 0 := by
  induction k with
  | zero => simp [R2row,R2zero]
  | succ k ih =>
    rw [R2row]
    cases a : Nat.ble (col n h k) 6 with
    | false =>
      rw [cond_false,ih]
      by_cases hki : e/7 = k
      · have bad : col n h k ≠ e%7 := by
          intro q
          have hh := Nat.ble_eq.mpr (show col n h k ≤ 6 by omega)
          rw [a] at hh
          contradiction
        simp [hki,bad]
      · simp only [show e/7 < k+1 ↔ e/7 < k by omega]
    | true =>
      have hh := Nat.ble_eq.mp a
      rw [cond_true,Nat.lor_eq,Nat.shiftLeft_eq',R2or,ih,R2at _ _ _ (hf k)]
      unfold loc
      by_cases hki : e/7 = k
      · simp only [hki]
        by_cases hm : col n h k = e%7
        · simp [hm,show 7*k+e%7=e by omega]
        · simp [hm,show 7*k+col n h k≠e by omega]
      · simp [show 7*k+col n h k≠e by omega, show e/7 < k+1 ↔ e/7 < k by omega]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2cover (n h : Nat) := R2row n h (fun _ => 127) 7
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2letter (n h i : Nat) :=
  let t := rank n h i
  t + (bif R2uniqueness n t then 120 else 56)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2paint (n : Nat) : Nat → Nat
  | 0 => 0x3f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf
  | h+1 =>
    let old := R2paint n h
    let word := R2row n h (R2letter n h) 7
    word ||| (old ^^^ (old &&& R2cover n h))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2base (n : Nat) := R2paint n 6
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2letter_lt (n h i : Nat) : R2letter n h i < 128 := by
  have t : rank n h i < 8 := by unfold rank entry; omega
  simp only [R2letter]
  cases hu : R2uniqueness n (rank n h i) <;> simp only [cond_true,cond_false] <;> omega
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2some (p : Nat → Bool) {h k : Nat} (hk : h < k) (ok : p h = true) :
    someAt p k = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [someAt,Bool.or_eq_true]
    by_cases t : k = h
    · exact Or.inl (t.symm ▸ ok)
    exact Or.inr (ih (by omega))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2start (n e : Nat) (he : e < 49) : code (R2paint n 0) e = 63 := by
  have tab : ∀ j : Fin 49, code (R2paint 0 0) j.val = 63 := by decide +kernel
  exact tab ⟨e,he⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2cover_eq (n h e : Nat) (he : e < 49) :
    code (R2cover n h) e = if col n h (e/7) = e%7 then 127 else 0 := by
  simp only [R2cover,R2row_eq _ _ _ _ (fun _ => by decide : ∀ _ : Nat, 127 < 128),
    show e/7 < 7 by omega,true_and]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2paint_ok (n e : Nat) (he : e < 49) (k : Nat) (hk : k ≤ 6) :
    primary n (R2paint n k) e = true := by
  induction k with
  | zero => simp only [primary,tag,R2start n e he]; rfl
  | succ h ih =>
    have step : code (R2paint n (h+1)) e =
        if col n h (e/7) = e%7 then R2letter n h (e/7) else code (R2paint n h) e := by
      rw [R2paint]
      simp only [R2or,R2and,R2xor,R2cover_eq n h e he,R2row_eq _ _ _ _ (R2letter_lt n h),
         show e/7 < 7 by omega,true_and]
      split
      · rw [R2full,Nat.xor_self,Nat.or_zero]
      · rw [Nat.and_zero,Nat.xor_zero,Nat.zero_or]
    by_cases a : col n h (e/7) = e%7
    · rw [if_pos a] at step
      let t := rank n h (e/7)
      have ht : t < 8 := by unfold t rank entry; omega
      have hi : tag (R2paint n (h+1)) e = t ∧ target (R2paint n (h+1)) e = 7 ∧
          (unique (R2paint n (h+1)) e != 1 ||
            single (flags (fun i => rank n 0 i == t) 7)) = true := by
        simp only [tag,target,unique,step,R2letter,R2uniqueness_eq]
        unfold t at ht ⊢
        cases q : single (flags (fun i => rank n 0 i == rank n h (e/7)) 7) <;>
          simp <;> omega
      rw [primary]
      simp only [hi.1,hi.2.1,hi.2.2,beq_self_eq_true,Bool.true_and,Bool.and_true]
      rw [Bool.or_eq_true]
      exact Or.inr (R2some _ (h := h) hk (by simp [a,t]))
    · rw [if_neg a] at step
      simp only [primary,tag,target,unique,step]
      exact ih (by omega)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2taken (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => R2taken n k ||| R2cover n k
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2multi (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => R2multi n k ||| (R2taken n k &&& R2cover n k)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2places := 0x1020408102040810204081020408102040810204081020408102040810204081020408102040810204081
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2must (n : Nat) := R2multi n 6 &&& R2places
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2taken_ok {n k e : Nat} (he : e < 49) (p : code (R2taken n k) e ≠ 0) :
    ∃ i, i < k ∧ col n i (e/7) = e%7 := by
  induction k with
  | zero => simp [R2taken,R2zero] at p
  | succ k ih =>
    rw [R2taken,R2or,R2cover_eq n k e he] at p
    split at p
    · exact ⟨k,Nat.lt_succ_self _,by assumption⟩
    · rw [Nat.or_zero] at p
      obtain ⟨i,hi,gi⟩ := ih p
      exact ⟨i,Nat.lt_succ_of_lt hi,gi⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2multi_ok {n k e : Nat} (he : e < 49) (p : code (R2multi n k) e ≠ 0) :
    ∃ i j, i < j ∧ j < k ∧ col n i (e/7) = e%7 ∧ col n j (e/7) = e%7 := by
  induction k with
  | zero => simp [R2multi,R2zero] at p
  | succ k ih =>
    rw [R2multi,R2or,R2and,R2cover_eq n k e he] at p
    by_cases h : code (R2multi n k) e = 0
    · rw [h,Nat.zero_or] at p
      split at p
      · rw [R2full] at p
        obtain ⟨i,hi,gi⟩ := R2taken_ok he p
        exact ⟨i,k,hi,Nat.lt_succ_self _,gi,by assumption⟩
      · simp at p
    obtain ⟨i,j,hij,hj,gi,gj⟩ := ih h
    exact ⟨i,j,hij,Nat.lt_succ_of_lt hj,gi,gj⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2many {n e : Nat} (he : e < 49) (p : code (R2multi n 6) e ≠ 0) :
    single (own n e) = false := by
  obtain ⟨i,j,hij,hj,gi,gj⟩ := R2multi_ok he p
  have size : own n e < 2^6 := by
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    cases q : (own n e).testBit k with
    | false => rfl
    | true => exact (Nat.not_lt_of_ge hk ((bitOwn _ _ _).mp q).1).elim
  have tab : ∀ x : Fin 64, ∀ a b : Fin 6,
      a.val < b.val → x.val.testBit a.val = true → x.val.testBit b.val = true →
      single x.val = false := by decide +kernel
  exact tab ⟨_,size⟩ ⟨i,Nat.lt_trans hij hj⟩ ⟨j,hj⟩ hij
    ((bitOwn _ _ _).mpr ⟨Nat.lt_trans hij hj,gi⟩) ((bitOwn _ _ _).mpr ⟨hj,gj⟩)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2mandatory_ok (n e : Nat) (he : e < 49) : mandatory n (R2must n) e = true := by
  have tab : ∀ j : Fin 49, code R2places j.val = 1 := by decide +kernel
  simp only [mandatory,R2must,R2and,show code R2places e = 1 from tab ⟨e,he⟩,Nat.and_one_is_mod]
  by_cases h : code (R2multi n 6) e = 0
  · rw [h]; rfl
  · rw [R2many he h]
    have eq : code (R2multi n 6) e % 2 = 0 ∨ code (R2multi n 6) e % 2 = 1 := by omega
    rcases eq with hh|hh <;> rw [hh] <;> rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2every_ok (n m k : Nat) (hk : k ≤ 49) :
    every (fun e => primary n (R2base n) e &&
      mandatory n (if m == 0 then 0 else R2must n) e) k = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [every,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨R2paint_ok _ _ hk _ (by decide : 6 ≤ 6),?_⟩,ih (by omega)⟩
    split
    · simp only [mandatory,R2zero]; rfl
    · exact R2mandatory_ok _ _ hk
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2rows (f : Nat → List Nat → List Nat) (L : List Nat) :=
  f 0 (f 1 (f 2 (f 3 (f 4 (f 5 (f 6 L))))))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2visit (n j : Nat) : Nat → Nat → Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, _, x, L => x::L
  | k+1, busy, seen, rep, x, L =>
    let h := 5-k
    bif Nat.beq (Nat.land seen (flag h)) 0 then
      R2rows (fun i t =>
        let a := axes n h i
        bif Nat.beq (Nat.land busy a) 0 then
          let e := loc n h i
          let o := R2owner n e
          bif Nat.beq (Nat.land o (flag j)) 0 then
            let r := Nat.lor rep (Nat.land seen o)
            bif Nat.beq (Nat.land r (Nat.sub r 1)) 0 then
              R2visit n j k (Nat.lor busy a) (Nat.lor seen o) r (Nat.lor x (flag (7*e))) t
            else t
          else t
        else t) L
    else R2visit n j k busy seen rep x L
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2stage (n j h : Nat) (f : Nat → Nat → Nat → Nat → List Nat → List Nat)
    (busy seen rep x : Nat) (L : List Nat) : List Nat :=
    bif Nat.beq (Nat.land seen (flag h)) 0 then
      R2rows (fun i t =>
        let a := axes n h i
        bif Nat.beq (Nat.land busy a) 0 then
          let e := loc n h i
          let o := R2owner n e
          bif Nat.beq (Nat.land o (flag j)) 0 then
            let r := Nat.lor rep (Nat.land seen o)
            bif Nat.beq (Nat.land r (Nat.sub r 1)) 0 then
              f (Nat.lor busy a) (Nat.lor seen o) r (Nat.lor x (flag (7*e))) t
            else t
          else t
        else t) L
    else f busy seen rep x L
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2stage_eq (n j k : Nat) :
    R2stage n j (5-k) (R2visit n j k) = R2visit n j (k+1) := by
  funext busy seen rep x L
  rw [R2visit]
  rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2unroll (n j : Nat) :=
  R2stage n j (5-5) (R2stage n j (5-4) (R2stage n j (5-3)
    (R2stage n j (5-2) (R2stage n j (5-1) (R2stage n j (5-0) (R2visit n j 0))))))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2unroll_eq (n j : Nat) : R2unroll n j = R2visit n j 6 := by
  unfold R2unroll
  rw [R2stage_eq n j 0,R2stage_eq n j 1,R2stage_eq n j 2,
      R2stage_eq n j 3,R2stage_eq n j 4,R2stage_eq n j 5]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2menus (n : Nat) : Nat → Nat → List Menu
  | 0, _ => []
  | k+1, m =>
    bif Nat.beq m 0 then []
    else
      let d := m%8
      let j := 7-d
      (8*d,(R2unroll n j 0 (flag j) 0 0 []).eraseDups)::R2menus n k (m >>> 3)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2samples : List Nat → Nat → List Batch
  | [], _ => []
  | n::ns, m =>
    let w := m%262144
    (R2base n,(if w == 0 then 0 else R2must n),R2menus n 6 w)::R2samples ns (m >>> 18)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
abbrev R2sub (A B : List Nat) := ∀ x ∈ A, x ∈ B
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2row_ok (f : Nat → List Nat → List Nat) (p : Nat → Bool) (L X : List Nat)
    (q : R2sub (R2rows f L) X)
    (step : ∀ i z, R2sub (f i z) X → p i = true ∧ R2sub z X) :
    Cat.Fast.rows p = true ∧ R2sub L X := by
  obtain ⟨a0,q0⟩ := step 0 _ q
  obtain ⟨a1,q1⟩ := step 1 _ q0
  obtain ⟨a2,q2⟩ := step 2 _ q1
  obtain ⟨a3,q3⟩ := step 3 _ q2
  obtain ⟨a4,q4⟩ := step 4 _ q3
  obtain ⟨a5,q5⟩ := step 5 _ q4
  obtain ⟨a6,q6⟩ := step 6 _ q5
  exact ⟨by simp only [Cat.Fast.rows,a6,a5,a4,a3,a2,a1,a0,Bool.and_true],q6⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2visit_ok (n j k busy seen rep x : Nat) (L X : List Nat)
    (q : R2sub (R2visit n j k busy seen rep x L) X) :
    Cat.Fast.visit n j X k busy seen rep x = true ∧ R2sub L X := by
  induction k generalizing busy seen rep x L with
  | zero =>
    rw [R2visit] at q
    rw [Cat.Fast.visit,List.contains_iff_mem]
    exact ⟨q x List.mem_cons_self,fun t ht => q _ (List.mem_cons_of_mem _ ht)⟩
  | succ k ih =>
    rw [R2visit] at q
    simp only [R2owner_eq] at q
    rw [Cat.Fast.visit]
    dsimp only at q ⊢
    cases a : Nat.beq (Nat.land seen (flag (5-k))) 0 <;> rw [a] at q
    · exact ih _ _ _ _ _ q
    simp only [cond_true] at q ⊢
    refine R2row_ok _ _ _ _ q ?_
    intro i z
    cases a1 : Nat.beq (Nat.land busy (axes n (5-k) i)) 0
    · exact fun t => ⟨rfl,t⟩
    cases a2 : Nat.beq (Nat.land (own n (loc n (5-k) i)) (flag j)) 0
    · exact fun t => ⟨rfl,t⟩
    cases a3 : Nat.beq (Nat.land (Nat.lor rep (Nat.land seen (own n (loc n (5-k) i)))) (Nat.sub (Nat.lor rep (Nat.land seen (own n (loc n (5-k) i)))) 1)) 0
    · exact fun t => ⟨rfl,t⟩
    exact ih _ _ _ _ _
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2shape (n must : Nat) : Nat → Nat → Nat → Bool
  | 0, _, used => must == 0 || used == 63
  | k+1, m, used =>
    bif Nat.beq m 0 then must == 0 || used == 63
    else
      let d := m%8
      let j := 7-d
      j < 6 && 8*d == 8*(7-j) && used &&& flag j == 0 &&
        (R2shape n must k (m >>> 3) (used ||| flag j) ||
          (R2unroll n j 0 (flag j) 0 0 []).eraseDups.isEmpty)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2shape_ok (n must k m used : Nat)
    (h : R2shape n must k m used = true) :
    Cat.Fast.menus n must (R2menus n k m) used = true := by
  induction k generalizing m used with
  | zero => exact h
  | succ k ih =>
    rw [R2shape] at h
    rw [R2menus]
    cases a : Nat.beq m 0 <;> rw [a] at h
    · simp only [cond_false, Bool.and_eq_true,Bool.or_eq_true] at h
      simp only [cond_false,Cat.Fast.menus,Nat.mul_div_cancel_left _ (by decide : 0 < 8),
         Bool.and_eq_true,Bool.or_eq_true]
      refine ⟨⟨h.1,?_⟩,?_⟩
      · rw [R2unroll_eq]
        exact (R2visit_ok _ _ _ _ _ _ _ _ _ (fun _ ht => List.mem_eraseDups.mpr ht)).1
      · exact h.2.elim (fun t => Or.inr (ih _ _ t)) Or.inl
    · exact h
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2audit : List Nat → Nat → Bool
  | [], _ => true
  | n::ns,m =>
    let w := m%262144
    let t := if w == 0 then 0 else R2must n
    R2shape n t 6 w 0 && (t >>> 343 == 0) &&
    R2audit ns (m >>> 18)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2audit_ok {ns : List Nat} {m : Nat} (h : R2audit ns m = true) :
    Cat.Fast.zip ns (R2samples ns m) = true := by
  induction ns generalizing m with
  | nil => rfl
  | cons n ns ih =>
    simp only [R2audit,Bool.and_eq_true] at h
    rw [R2samples,Cat.Fast.zip,Cat.Fast.valid]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨R2shape_ok _ _ _ _ _ h.1.1,h.1.2⟩,R2every_ok _ _ _ (by decide)⟩,ih h.2⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2word (i : Nat) : Nat :=
  (bif Nat.ble i 701 then
  (bif Nat.ble i 574 then
    (bif Nat.ble i 249 then
      ((0x4f40000162a7295c4f20000153a309a74e78000152fb2a774e1d000183a62ae14e1c0001d9b82ecf4c68000155b30e3f4bc0000154db050f4bba000155052f094b940001701012af4b4f0001839862cf4b4f0001676025c74b4f0001676004f74b470001dc8725d84b2e000130da22e14b2e0001100a14d14b060001883667614afe000167fa63314af800012a2f83bf4aee000160e114bd4aa900012675bbb64a000001e1078b5447d2000143092ec647b80001559b09a747a80001bbb7267447a8000109af2674474300012ec714d0472d00012a7e60e1470a000155050e39470a000150552a5946b7000162c8839f46b7000162c8212f46b60001212e62c946ae000175aa714146ae00010509bbb646a8000125dfbbb7469f0001dc78bbaf469f0001b8e431e8469f00012a708ce7469f00012a706c17469600010ff214d14690000130142b93468700016298836f468700012a586bff468700012a58098f468700010e3870af467e000125a9bbb6467800010a040ecb460d0001bbb60aa145c1000170ae136a45c0000153a309a745c000014f0b8ccf45c000014aa312a744ec0001d97070b744440001b9600997443000010997bf14442c0001be2809974303000104f0710c4261000188364ef24260000154f309a7425b000104d82b7c42160001354227914210000121470dff4207000125d8677f420600012ec6913141ff0001bbb7838041f8000162cf913f41ef00012a7009a741ef000109a06c1741e7000110200b5b41e600018381bbb641e100010eca0a0541d700012a58098f41d7000125a804df41d7000109888ccf41d7000109882a5f41ce0001277a30f1415b0001911f65e8415a000153d187ee413000010e472b8440a000012f1766c436810001b8b504fe34f800013003839f3451000104de8b52344a00012f856bf934410001415d09ae339700014fa8914f3396000141e6838133770001bbb741e033770001837767483370000154470997336700014f78911f335f000109af41c8335f0001099741c832750001676e0ec130f100014216759230f000012c1362b730f00001277b41cf3049000141ce277a30430001836846f43020000142070a542f6c0001218b09882f1700014b288ccf2f1700014b28098f2f0f0001bbb742102f0f0001676f4b402f0e000170a9dc862f0e000170a98cd62f0e00014fd96c062f0e00010e39bbb62f0e00010e3962a62f0e00010e3946862f08000175d467db2ee700014af88c9f2ede00014fa96bd62ece0001dad9853d2ece000109a64b412ec700016c074fd82ec6000170618c8e2ec000019137541f2e7100010a5542062e70000141d70b442e51000162e635422de00001676fdf6c2c4100014216151a2c40000127db542f2c1500010e468dc92b920001301546912ac30001838714282a7f000182544c582a7f000162b041e72a7f0001469004f72a7600014b4183a62a70000113f40f732a5f000154378c802a5e00014b2983762a5e00014b2967562a5e0001098941d62a5800017124632b2a580001098fc0372a360001838662b12a1700014fe76bf829c00001541fbd3427db0001542f0c182791000162e6556a26d30001836f2af0268a00012af174e6263b00010988302c2630000162ef49842625000162990ac225e7000141f8839f25e7000141f862cf25e7000141e062b725e60001620142c525df0001dc8762e025de000146a962d625d80001677f913f25cf000141e0838725cf000109a08ce725cf000109a06c1725cf000109a04b4725ce0001836e41c925ce000162e6421125c0000146978c8f25b70001bba8dc7f25b700010e3870af25b7000109888ccf25b7000109886bff25b7000109884b2f25ae00010b5a14d124090001bd4d0e4622e100010e3e34e222da0001355505092233000109a0356c2233000104f030bc211f000104f06767211700014fe78368154d0001676e8499152100018a35c03614d000010ff3883714d000010b4341e714bd0001bbb625111429000125c68fea1429000125ae0b5a142800010f3362cf142800010ae32edf142800010a9b8387142200010f458831142200010f4567611381000188366f1a137a00010eb56bf9137a00010eb54b2913700001838f2bb413580001e107300412c70001b9d46da012c700014af88c9f12c60001c02ee0f912be000190328b6912af00012f5c4f4012ae0001bbaedc7912a70001e107752812a70001dc87674812a700016c07881812a7000126e82bb312a6000133716bbe12a00001544783a711c0000125cfb9ec109d000162beb8410eed0001bbb665910ed1000183860b420eca00010a0546790e470001bd4c24080e4700018368629f0e4700016298836f0e470001629841cf0e4700014678881f0e470001467825af0e4700012a588ccf0e4700012a586bff0e46000125c646910e3e000170a9dc860e3e000170a98cd60e3e00012f0983760e1700014648671f0e160001421662e10e16000141fe62c90e0f00014b4f83800e080001707fdc870c180001151b42170ac8000113cb62e70a210001421614720a200001133b677f09ec0001137b629809af0001442cbe1009af000141e0838709a70001dc878cc809a70001bbb746a809a60001559a47b909a600014b41bbb609a600012a7162be09970001bba8dc7f0997000141c8836f0997000125a8674f0996000162e642110996000154463371098f0001bbb74b40098f00016787839805fd000183690eca058a00010ed18c8605170001241cb8b804ff0001bba8dc7f >>> ((i-0)*64)) % 18446744073709551616 + 18446744073709551616)
      else
      (bif Nat.ble i 499 then
        ((0xbbb700014b406c17bbb700014b402a77bbb700014b4009a7bbb700014b282a5fbbb700014b28098fbbb7000146a825dfbbb70001421062e7bbb700012f080e3fbbb700012a7009a7bbb700012a586bffbbb700012a584b2fbbb700012a58098fbbb7000129d40560bbb7000109a02a77bbb7000109886bffbbb7000109882a5fbbb70001050846afbbb7000104f06767bbb7000104f04697bbb7000104d8674fbbb7000104d825afbbb60001836e6299bbb6000181210c35bbb6000166092285bbb6000162ce2129bbb600012a5e4b29b96000012a7f11bcb9490001444509aeb948000125cf44d4b948000109af427cb8b90001241d0516b84100010d25421eb840000141d70b44b811000116552f1697a00001421f27ac95ee000125de46a995be000125ae467993da00018ac1421693090001daa562a69308000146872c149308000109af277c915700017528338f91560001b8410d25913e000162ce41f99137000112c72ed8913600012ec14aee911f000126e834e3911e000140b253299039000147a5bbb690350001e10615219018000186a3629f8cd7000170a82f0f8ca6000162ce21298c9e00012a29c0368c9800016bcfe1078c87000125b709888c110001421614728bfa000182b146ae8b68000182532eaf8b3a00019019629e8a19000146ae93da8a18000181032eaf8930000112afb92c8930000112afb89c883f0001dc78bbaf883f00016c104b47883e0001421662e1883e000141313425883700010e174648883600014691dc868836000125c141ee8836000125c109ae8827000170a80e3f882700016bf8098f881e000146790e46881e000125a9bbb687f700016bc84aff87f70001338812bf87f60001dc7ebba987ef0001dc8746a887ef0001bbb725a887ef000109af25c087ef0001099725a887ee00014649c0368760000195434b4785b800012a67daa485b800012a67bf1485280001469f2c2c84980001469f2c2c849500014b06df8983a70001677846af83a70001677825df83a6000170664f91839f00010b701473839e00010f321429838f000167604697838f0001676025c7838f00014b4009a7838f000146a825df83870001471054c3838600012111bbb683860001211104fe838600010b421021837700016748467f83770001674825af837700014fd82f0f837700014b286bff837700014b282a5f837700014b28098f837700012f080e3f837700012a704b478376000145e12f5d836f0001bbb74210836f000125cf41e0836e000162992a66836e000162990e46836e000141c9bbb6836e000141c925b6836e000141c909ae836e000141c90996836e000120f9bbb68368000126242f9b82ca000190c125de8209000125c66fc28208000186d36bcf81b00001bbb721ac81aa00018ac10df6810800016757df54777800010997daa4753600012eae9119752f0001bbb70988752f00012a7f4690752f000109af25c074ff0001bbb741c873b200016a9988367351000125c66fc2735000016e8b2a5f733b00012f0f633072c800010997b9d472390001b9ed25ce70b700018cc8098f70ae00012f09837670ae00010e394686707f0001051741e070600001913746876ff10001050e340a6f49000109a675c26f4800016a83881f6e490001da45838e6da10001b9d504fe6c8000012137b9ec6c1600012a7183766c16000109a141ee6bff0001051721286bfe00014b2983766bd70001c028e0ff6bcf0001bbb74b286b400001622b911f6ad0000112c731cc681300012ec7430867e10001098e6f3267da000175d52f0967da000171254b2967870001839841ff6778000125df12c7676f0001838041e7676f00014b4009a7676e0001911e4f7967670001bbb725a867670001bbb704d8676700012f17467867670001211f05086766000125c109ae675700014b282a5f674f0001c03787e8674f0001bbb746a8674e00014c524309674800012ad42f9b674800010a04137b672600012a764b41672600010e3e2f096719000112c625de6718000187efe10766dd0001dc8645e165e800016f33098f6500000187f75044633100014b4673ca632a000175d50e39632a000171252a5962ef0001dc78bbaf62e7000125cf09a062e0000142170e1762d70001dc78bbaf62cf000109af41e062ce0001212909ae62ce00012129051662bf0001bba8dc7f62bf00014690883762bf00012a7009a762bf000125d8050f62b70001bbb7212862b7000125cf41c862b600018381bbb662b6000141e109ae62b600012c1230f162a700012a588ccf62a700012a584b2f62a700012a58098f62a700010e382f0f629f000110c8151b629e000141c9bbb6629e000141c925ce629e000141c9099662980001836fdc876298000126242aeb621200016ff187ee6200000109af442c6200000109af415c61e000016fdb098f617000014fe7357460c500014656137155a00001bbb721ac55210001098e4f0a55210001098e3032546700018c982a2f546700017078914f544f000170600df75447000182b087ab5436000109a68ce1541e0001098e8cc9538c00012f78bbb753290001629e45aa52b500016c1eb931529d00016c06b94952110001b92d12ae5045000187f661714fe700016bf88ccf4fe700016bf82a5f4fde000173e265e94fde00012f09bbb64fde00012f0983764fde00012f0967564fde00010e3983764fde00010e3962d64fae00010a3a13814f9e000162b621114f9e00012a766c114f9e000109a66c114f870001bca416404f86000109a66c11 >>> ((i-250)*64)) % 18446744073709551616 + 18446744073709551616)
        else
        ((0xe107000191482edfe107000191480e0fe107000191302ec7e107000175ac82d0e10700016f642b70e107000133705447e1060001836e41c9e10600014b462a71e106000146ae25d9e106000146ae0509e1060001335e74f9e106000125de46a9e106000109a66c11e1060001098e4b29e0f80001c02f09afdf880001468716e4df3c00018e5825cfde38000125b740ccde1d0001912648e1de1c0001573809afdcfc00011250211fdc8700018cc82a5fdc8700018cc8098fdc87000188306767dc870001883025c7dc870001881825afdc8700018368629fdc87000170a84fdfdc87000170a80e3fdc8700016b744700dc87000162e04217dc8700014fd80e3fdc8700014b4009a7dc8700014b282a5fdc8700012a58098fdc87000125c04697dc87000125a8467fdc860001671e87e9dc860001464e6719dc86000142162141dc8600012631460ddc86000109a62a71dc860001098e6bf9dc86000104f64691dc7e0001bba98376dc7e0001bba946b6dad90001853d6786dad8000146b72df4da310001651546b6da18000125b760dcda0100016e45883eda00000183a716fcd9a0000125b740b4d99d00012f164431d988000104ff442cd86500018c8e0ec1d865000187f60a11c03700015428335fc0360001839e62c9c036000146ae8849c03600012f0e0e39c03600012c198aadc03600010e0e7079c0360001098e8cc9c0280001e0ff2137beb8000109af289cbe0c0001443070b7bd4c000131d08cd7bcd500018c8e0ec1bcd5000187f60a11bbb70001838062b7bbb70001838041e7bbb70001676025c7bbb7000162c841ffbbb700016298836f >>> ((i-500)*64)) % 18446744073709551616 + 18446744073709551616)))
    else
    (bif Nat.ble i 699 then
      ((0xe10600014fe700016bf80989e0700001dbc1000109a64b47dc87000170a800010e394686dc87000167da000175d50e3fdbc00001e071000121370516dad500016bf800012a592c14da5d000170a800012f0982ccda2d00012f0800010e390fdcda1500012a580001098926d4d9b500014fd800012f092f8cd90d000125d800010509b8ccbf1500014690000104f70879bf1500014690000104f1b9d4bf1500014690000104f1b824becd000170a800012f0982ccbe9d00012f0800010e390fdcbe2500014fd800012f092f8cbc400001c0f1000143084c69bc400001c0f1000109a64b47bbb700014bba000155050e3fbbb70001137a00010eb5098fbbb6000109af000122323043b95d00014678000125af8dc9930f0001723e0001646b44ea907b000121290001050854da8c4500018cc8000109890b448a4a00018eb300010eb40a05892d00014fd800012f0f30b1865d00012f0800010e39616c838600012111000104f0469782cd0001137a00010a1b26d4825500012f0800010e39621481c500012f0800010e39b8cc77790001da450001676025c772dd00018cc800014b29852470fb00012129000105166a9870ae000134340001262541cf6e4e000172c3000131ca36876c1f00018830000171126c916bfe00018cc90001dc78bbaf6acd00016bf800010989b8b46a83000125a900010e4663306a2200016e8b00010eb40a05690e000168eb0001496a52bf690500012a5800010989289c677f0001098e000171246c75676e0001bc400001c0f1421f67670001bbb70001218a2f8567670001b7f900010d2525d865e90001e107000175106a2265910001100d000162b08387658d0001304200012b93622c65120001699f0001087e088b62a700012a5800010989bbb6616d0001632a000167db136c56af0001777e000172c3924255b5000170a800012f091534552100018377000167480b5a544e00010e470001218a2aeb53130001136400010eb58eb2529d0001137a00010ecb48dc520d00016bf80001098f0aa1520d0001137a00010ecb496c50f60001556b0001744262074fdf0001211f0001061213f54fde000170a90001dc78bbaf4c68000143090001dc7ebbaf4bc0000154db0001677983a64bc0000150670001713671414aa500014b280001098f0aa1496d00012a5800010989442c46490001c03600018377674844300001098e00012a5966ac41e70001dc7e0001bba96298372500016c10000109a70a113724000129450001425a506b370d00016bf80001098928b4367d00016bf8000109892944357500016bf80001098929443561000130b00001bbaedc7f34cc000126d50001263a344b345000012ae700016c867141327500012f0800010e392d3431e500014b2800012a5948c431e500014b280001098926d430dd00014b40000109a1289c2ee600010517000122da30eb2c1500012a580001098926d42b0d00014690000104f1208c2af000013451000148c956a82af00001340b000146a9bbb628a0000170ae00012f0981c427c40001355d00014b280989277b000141c9000125a80c0221c200012f7300010f4413f517010001125000018661819816fd000183980001212f206116fd000183980001212924ac16e500014b28000109890d0c16e500014b28000109890b4416e500012f0800010e3911bc165500014b28000109890b44165500012f0800010e39124c164000018cce0001098f0aa1156500011422000106130874153500014b28000109890d0c153500014b28000109890b44153500012f0800010e39daa4153500012f0800010e3911a4151d00012f0800010e390fdc149000014696000104f70879149000014696000104f1b824142800010ac90001dc7ebbaf141500014b28000109890d0c12500001330000012e51087911bd00012a70000109a10bec11a50001470a00014bbb14a4100d00014690000104f1b9d40ff500012aea0001344bda440f6500012a58000109890b440eed00010f720001142316540b5b0001881900016bf830320b5b000167490001837682b00b5b000125a9000109960c180b5b000125a9000109883032 >>> ((i-575)*96)) % 79228162514264337593543950336 + 79228162514264337593543950336)
      else
      (bif Nat.ble i 700 then
        0x1c0f00001bc410001676f0001838041e7
        else
        0x145c00001413700016206000161e10001dc7ebbaf)))
  else
  (bif Nat.ble i 704 then
    (bif Nat.ble i 702 then
      0x145c0000141370001620600016b2b00016749bbb6
      else
      (bif Nat.ble i 703 then
        0x161e000016b6700018c36000190c10001bbaedc7f
        else
        0x1c02e00010004000200010001bdc20001bdff0001dece0001da43b81c0003b81c0001212900010f6440d0))
    else
    (bif Nat.ble i 705 then
      0x1000200010001538d8a1200030001de958562000100030002000100017010335e00030001d835335800030002000100016f65544000030001151d12a0
      else
      (bif Nat.ble i 706 then
        0x1d95800010003000200010001c02e00010004000200010001bdc20001bdff0001dece0001da43b81c0003b81c0e8400030001dc87137a000111a9000300020001000125408c8600030001bdc54ae0
        else
        0x1538d00018c800001000300020001151a000100020001000100030004000200012e7700017016000166b787860001000200010001beb3de2c00030001d833d97c0001e07162ce00030001000200010001b7ff0001da1e0001de93bf0c00030001de93bf0c0001e07162ce00016f490001c037095800010509b8cc))))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2cert : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => R2word (v%8192)::R2cert k (v >>> 13)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2pair (mode A B C a b c x y z : Nat) : Link :=
  bif Nat.beq mode 0 then
    bif Nat.beq a x then (d B b y,d C c z) else (0,0)
  else bif Nat.beq mode 1 then
    bif Nat.beq b y then (d A a x,d C c z) else (0,0)
  else bif Nat.beq c z then (d A a x,d B y b) else (0,0)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2cond {α : Type} (b : Bool) (x y : α) :
    (bif b then x else y) = (if b then x else y) := by cases b <;> rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2pair_eq (mode A B C a b c x y z : Nat) :
    R2pair mode A B C a b c x y z = pair mode A B C a b c x y z := by
  simp only [R2pair,R2cond,R2beq,pair]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2baseLink (m t e f : Nat) : Link :=
  let i := e/7
  let j := e%7
  let k := tag m e
  let h := target m e
  let a := f/7
  let b := f%7
  let c := tag m f
  let g := target m f
  bif Nat.ble e 48 && Nat.ble f 48 && Nat.ble k 6 && Nat.ble c 6 then
    bif Nat.ble t 2 then R2pair t 0 1 4 i j k a b c
    else bif Nat.beq t 11 then
      bif Nat.beq k c && Nat.beq (unique m e) 1 && Nat.beq (unique m f) 1 then
        (d 2 i a, d 6 b j)
      else (0,0)
    else bif Nat.ble h 5 && Nat.ble g 5 then
      bif Nat.ble t 5 then R2pair (t-3) 2 1 5 i j h a b g
      else R2pair (t-6) 5 3 4 h i k g a c
    else (0,0)
  else (0,0)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2lt (a b : Nat) : Nat.ble a b = true ↔ a < b+1 := by
  rw [Nat.ble_eq,Nat.lt_succ_iff]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2baseLink_eq (m t e f : Nat) : R2baseLink m t e f = base m t e f := by
  simp only [R2baseLink,R2cond,R2beq,R2pair_eq,base,Bool.and_eq_true,and_assoc,R2lt]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2read (m w : Nat) : Link :=
  let a := (w - 16)/2
  let p := R2baseLink m (a%12) (a/12/49) (a/12%49)
  bif Nat.beq (w%2) 0 then p else (p.2,p.1)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2read_eq (m w : Nat) : R2read m w = readLink m w := by
  simp only [R2read,R2cond,R2baseLink_eq,R2beq,readLink]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2step (m w : Nat) (s : List Link) : List Link :=
  bif Nat.ble w 4 then step m w s else R2read m w :: s
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2step_eq (m w : Nat) (s : List Link) : R2step m w s = step m w s := by
  simp only [R2step,R2cond,R2read_eq,Nat.ble_eq]
  split
  · rfl
  · have h : ∃ k, w = k+5 := ⟨w-5,by omega⟩
    obtain ⟨k,rfl⟩ := h
    rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2walk (m : Nat) : Nat → Nat → List Link → Bool
  | 0, _, _ => false
  | n+1, w, s =>
    bif Nat.beq w 0 then
      match s with
      | [] => false
      | p::_ => clash p.1 p.2
    else R2walk m n (w >>> 16) (R2step m (w%65536) s)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2walk_eq (m k w : Nat) (s : List Link) : R2walk m k w s = run m k w s := by
  induction k generalizing w s with
  | zero => rfl
  | succ k ih =>
    rw [R2walk.eq_def,run.eq_def]
    simp only [R2cond,R2beq,R2step_eq,ih]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2replay : List Nat → List Nat → Bool
  | [], [] => true
  | m::ms, w::ws => R2walk m 80 w [] && R2replay ms ws
  | _, _ => false
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2replay_eq (ms ws : List Nat) : R2replay ms ws = replay ms ws := by
  induction ms generalizing ws with
  | nil => cases ws <;> rfl
  | cons m ms ih => cases ws with
    | nil => rfl
    | cons w ws => rw [R2replay,replay,R2walk_eq,ih]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2loop (f : Nat → List Nat → List Nat) : List Nat → List Nat → List Nat
  | [], t => t
  | x :: xs, t => f x (R2loop f xs t)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2produce (must : Nat) : List Menu → Nat → Nat → List Nat → List Nat
  | [], seen, m, t => bif Nat.beq (Nat.land seen must) must then m::t else t
  | (d,xs)::rest, seen, m, t =>
    bif Nat.beq (Nat.land (Nat.lor seen (pool ((d,xs)::rest))) must) must then
      R2loop (fun x u =>
        bif Nat.beq (Nat.land seen x) 0 then
          R2produce must rest (Nat.lor seen x) (Nat.xor m (Nat.mul x d)) u
        else u) xs t
    else t
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2loop_eq {f : Nat → List Nat → List Nat} {g : Nat → List Nat}
    (h : ∀ x t, f x t = g x ++ t) (xs t : List Nat) :
    R2loop f xs t = xs.flatMap g ++ t := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [R2loop,h,List.flatMap_cons,List.append_assoc,ih]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2produce_eq (must : Nat) (G : List Menu) (seen m : Nat) (t : List Nat) :
    R2produce must G seen m t = outputs must G seen m ++ t := by
  induction G generalizing seen m t with
  | nil =>
    rw [R2produce,outputs,R2beq]
    change (bif (seen &&& must == must) then m::t else t) = _
    cases a : (seen &&& must == must) <;> simp
  | cons a rest ih =>
    obtain ⟨d,xs⟩ := a
    rw [R2produce,outputs,R2beq]
    let c := ((seen ||| pool ((d,xs)::rest)) &&& must == must)
    change (bif c then _ else _) = (if c then _ else _) ++ t
    cases a : c
    · simp
    simp only [cond_true, if_true]
    apply R2loop_eq
    intro x v
    rw [R2beq]
    change (bif seen &&& x == 0 then _ else _) = (if seen &&& x == 0 then _ else _) ++ v
    cases e : (seen &&& x == 0)
    · simp
    simp only [cond_true, if_true]
    exact ih _ _ _
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2collect : List Batch → List Nat
  | [] => []
  | (m,t,G)::rest => R2produce t G 0 m (R2collect rest)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2collect_eq (D : List Batch) : R2collect D = D.flatMap collect := by
  induction D with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨m,t,G⟩ := a
    rw [R2collect,R2produce_eq,ih,List.flatMap_cons]
    rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2proof (ns : List Nat) (m k a : Nat) := (R2samples ns m, R2cert k a)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2join (p q : List Batch × List Nat) := (p.1 ++ q.1, p.2 ++ q.2)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2good (ns : List Nat) (p : List Batch × List Nat) :=
  Cat.Fast.zip ns p.1 = true ∧ verify p.1 p.2 = true
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2certify (ns : List Nat) (m k a : Nat)
    (h : (R2audit ns m && R2replay (R2collect (R2samples ns m)) (R2cert k a)) = true) :
    R2good ns (R2proof ns m k a) :=
  by
    rw [R2replay_eq,R2collect_eq,Bool.and_eq_true] at h
    exact ⟨R2audit_ok h.1,h.2⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2twice {A B C D : List Nat} (h : replay A B = true) (g : replay C D = true) :
    replay (A ++ C) (B ++ D) = true := by
  induction A generalizing B with
  | nil => cases B with
    | nil => exact g
    | cons => contradiction
  | cons x xs ih =>
    cases B with
    | nil => contradiction
    | cons y ys =>
      rw [replay,Bool.and_eq_true] at h
      rw [List.cons_append,List.cons_append,replay,Bool.and_eq_true]
      exact ⟨h.1,ih h.2⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2node (ns : List Nat) (m k a : Nat) := (ns, R2proof ns m k a)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2link (p q : List Nat × List Batch × List Nat) :=
  (p.1 ++ q.1, R2join p.2 q.2)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2ok (p : List Nat × List Batch × List Nat) := R2good p.1 p.2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2node_ok (ns : List Nat) (m k a : Nat)
    (h : (R2audit ns m && R2replay (R2collect (R2samples ns m)) (R2cert k a)) = true) :
    R2ok (R2node ns m k a) := R2certify _ _ _ _ h
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2link_ok {p q : List Nat × List Batch × List Nat}
    (a : R2ok p) (b : R2ok q) : R2ok (R2link p q) := by
  constructor
  · exact Cat.Fast.append a.1 b.1
  · simp only [verify,R2link,R2join,List.flatMap_append]
    exact R2twice a.2 b.2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2group (ns : List Nat) {p : List Nat × List Batch × List Nat}
    (a : R2ok p) (h : (ns == p.1) = true) : R2good ns p.2 := by
  rw [beq_iff_eq] at h
  rw [h]
  exact a
def r2p115 := R2node (fromKeys 15 0x1003c2000c040060800381001c20010040080400180000c1000400002040000000001000200001) 0x2277789ebe27af51ebd47afd1af746bd5ddd177745ddd17774b1fcac7f2ce75739d5 0 0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t115 : R2ok r2p115 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p116 := R2node (fromKeys 10 0x80121000a0200504002c080161000c020060400340801a1000f) 0x52fcd39bd4e6f54deb537ad4deb537ad4deb537ae2777 22 0x14428511683f435c232119035803e1ae0d7087443a21d10485fc3c81e40f207902fe1dd
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t116 : R2ok r2p116 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p117 := R2node (fromKeys 11 0x581000c08016041030208400500802810010020080400440802210009) 0x2f5a3bd68f5e9cd7a72cf93b3e4d397e4e5f947bd51ef54bf3 18 0x13c29d12401880c41d20e905f42fa09e10c0ae025412a01880c43461a3
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t117 : R2ok r2p117 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p118 := R2node (fromKeys 8 0xb01e0180f02c07a0603d0b01f0180f82c07e0603f) 0x7d599f566c9cbf272f566ed59bb8b3be2cef 32 0x49024812409204902485762500308aec4a005809b04d826c13608589b00d410b13601a84f427402c09e84e805805d04844f4121
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t118 : R2ok r2p118 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p119 := R2node (fromKeys 17 0x60330b01a0180d02c06a060350b01b0180d82c06e060370b01c0180e02c072060390b01d0180e82c0760603b) 0x1cdd57ea99faa6bba72ee9cb94eee53bd2a7f4a9f7d599f566aa3faa8fe9deaa77aad15ef457b 54 0x48420c09e882c482204090881024220415d8a3811e2bb0e084d826c1cd141001011e27c0e684d83261cd03500100b01350e501904f40090e009e84f40c00e009e84662330c988cc2422330c9848446623311984d405802c
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t119 : R2ok r2p119 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p120 := R2node (fromKeys 13 0x1602b030158580b00c0581602d030168580c00c06016031030188580c80c06416033) 0x25c9f9727d3f744fdd3b574ed5d14bbb52eef74e5dd396677a99de9cdd5 0 0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t120 : R2ok r2p120 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p121 := R2node (fromKeys 7 0x1809c2c050060280b0148180a42c0540602a) 0x3455f4fdd13f744fcd53f350000c0003 32 0x1488a4433000b1488a4433000b09684b410a08509684b44e227104282140c00600f2879412012d04804b43ca1e504809e812027a
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t121 : R2ok r2p121 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p122 := R2node (fromKeys 11 0x580800c04016021030108580900c04816025030128580980c04c16027) 0x2c5f3b17cd6f5c5bd722d7b8b5eea73ea9cf800030000f455f 120 0x4202b42a81ca041041c2a00820cc041c306198041041c1740820cc026c3061981508a845421ca041041c2a00820930498330126093072824c1260410acc3302200cc088044022004105401041a80d406a03501a808906a03501a808386a03501a808386a03501a80d406a03501a80d406a03501a808906a035012609306a024c1260d4049824c1a814306a03501a80d406a035003413d00d054015005289c02a00aa05502a81541be0df024037c1be0df06f837c1be14881783301ed14881783301ed
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t122 : R2ok r2p122 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p123 := R2node (fromKeys 12 0xb00d0180682c0360601b0b00e0180702c03a0601d0b00f0180782c03e0601f) 0x89ef627bdd2f6b4bda574ed5d3b5dcb9772ea9cfaa73e7a755e9d5 58 0x44016801e8a102d003d1418afc29603d15f852c07a2830c1860c24c2201508a8424c220093049824c0820410208104082041020810408204102083501a809306a03501a809306a024c12609306a03501a801a06a03501a801a06f837c034
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t123 : R2ok r2p123 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p124 := R2node (fromKeys 17 0x60510b0290181482c0a8060540b02a8181542c0ac060560b02c0181602c0b2060590b00b0180582c03006018) 0x1477751fb947eed62ef58bbd7c4f5f1395afa56be5bd716f5c4f5f13d7c8feaa3faa6bcb9af2e 50 0x2cc16600c851c0320fa07d03e81f80fc05802c03ca1e50f283e81f40fa07e03f01600b000d847c4da11f08f847c23e11f10b05404c015006288582a02600a803143ca1e50f287943ca17105d85c42e2297
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t124 : R2ok r2p124 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p125 := R2node (fromKeys 11 0x581300c0981604d030268581380c09c1604f030278581400c0a016051) 0x2fcd4bf35000030000e5c9f9727fb8aeee2baa9f3aa7cd4777 14 0x160198058051c3f81fc058066016016e0cc051c2cc166
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t125 : R2ok r2p125 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p126 := R2node (fromKeys 8 0xb0240181202c092060490b0250181282c0960604b) 0x4ee9d3ba7ea6afa9ab8f2be3caf73755cdd5 24 0xcc066033019813709b83541aa0cc06604dc26e0cc06604de26f0cc066033019800e80903541aa
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t126 : R2ok r2p126 := R2node_ok _ _ _ _ (by decide +kernel)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def r2block2111 := (R2link (R2link (R2link (R2link r2p115 r2p116) (R2link r2p117 r2p118)) (R2link r2p119 (R2link r2p120 r2p121))) (R2link (R2link r2p122 r2p123) (R2link r2p124 (R2link r2p125 r2p126))))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2ok2111 : R2good codes2111 r2block2111.2 := R2group codes2111 (R2link_ok (R2link_ok (R2link_ok (R2link_ok r2t115 r2t116) (R2link_ok r2t117 r2t118)) (R2link_ok r2t119 (R2link_ok r2t120 r2t121))) (R2link_ok (R2link_ok r2t122 r2t123) (R2link_ok r2t124 (R2link_ok r2t125 r2t126)))) (by decide +kernel)
def sample2111 := r2block2111.2.1
def cert2111 := r2block2111.2.2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem pass2111 : verify sample2111 cert2111 = true := r2ok2111.2
def r2p127 := R2node (fromKeys 11 0x181082c086060430b0220181102c08a060450b0230181182c08e06047) 0x22ef553dcd4f737aa9deaa75bc756f1dcd4f7353dfa54fe953 10 0x3301980c5862c3161980a806602a0198
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t127 : R2ok r2p127 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p128 := R2node (fromKeys 8 0x30318581900c0c816065030328581980c0cc16042) 0x567cde9577a55fe89dfa277d993f664e2ef5 10 0x3301980c5862c3161980a806602a0198
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t128 : R2ok r2p128 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p129 := R2node (fromKeys 16 0x30358581b00c0d81606d030368581b80c0dc1605f0302f8581800c0c016061030308581880c0c416063) 0xbf2737953de54d4af752bdf297bca5ef7b13dec4f751ddd4763caf8f2bf5f1ad7c6959f3 30 0x21c12d09204b421c12d096843825a124096843806010809d08d0342030003849022a0300f28420446223017079400e0bd
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t129 : R2ok r2p129 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p130 := R2node (fromKeys 10 0x30102180860c043860220301121808a0c0458602303011a1606b) 0x8d5f93d2f89ddfc7aa8b7ac0007715f9ceae0001efc9c 4 0x58877c1621df
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t130 : R2ok r2p130 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p131 := R2node (fromKeys 10 0x3011c1808f0c04806024430124180800c04106020c3010818085) 0x58eaf939ee00015397e52eee27bd4e7d5cd7a 5 0xdd10d01c4434071
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t131 : R2ok r2p131 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p132 := R2node (fromKeys 16 0xd05306829c3412c1a0970d04c068264341341a09b0d04e0682743413c1a09f0d0500682843414418093) 0x4f795a9f50001958fe9d3b8000600019477e9d3b80006715de3d576bcd7a8f5715dc0000 25 0xfe06f86441f212c03b84b01be12c09604b025821b10d886c43621b10d886c43621b10d84b02580cb
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t132 : R2ok r2p132 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p133 := R2node (fromKeys 10 0x168080b1000588202d40016a1a0a90d04a868290341461a0a5) 0x1dde2777880000000023ab74e7d654f7 13 0x3c01d80ec0f6075036809c0a015d036898c454039
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t133 : R2ok r2p133 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p134 := R2node (fromKeys 10 0x41720a0ba0105d0282d80416c0a0b70105b8202b000158080b4) 0xee2d7aae6eab9a54f7953debf16afc597ae65eb980000 1 0x3c
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t134 : R2ok r2p134 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p135 := R2node (fromKeys 16 0x1006709033c4019e100c10206084031c0818e220be0f05f0882fc3c17e220bd0f05e8882f03c1780a0b9) 0x5abf17ce55f396c59fb167fa99dea6740004000125e9e97a7af716bdc5800020000bb8b5 30 0x5022bc14683b458414e160085c51821710b8a3051828c14b0a2c52014914b0a5852c2b10a5052829414a1618a1c21a2c1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t135 : R2ok r2p135 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p136 := R2node (fromKeys 14 0x401a0240d21006909034c401a6240c81006409032440192240cb1006589033040198240ce) 0x27cd59f355397e4e5f9cbd672f5aeee2bbb8bbaa6eea9a2deb8b7ad6afc 41 0x9705484cc24223a025812c09624c126093406c0360c7012c09604b14f0a7842627b13d884c09604b025812855c2b01570ab856004b025812c55e2af1578abc55e2af
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t136 : R2ok r2p136 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p137 := R2node (fromKeys 10 0x401ce240d41006a090354401aa240d61006b09035c401ae240d0) 0xeecc800000000000000000354e7d539c0000000000000 7 0x29814c07b03d80f807c097
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t137 : R2ok r2p137 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p138 := R2node (fromKeys 9 0x240ed100768903b8401dc240e510072890398401cc240e7) 0x1e5e57979578ee5e3bbbb32 4 0x3d81ec07e03f
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t138 : R2ok r2p138 := R2node_ok _ _ _ _ (by decide +kernel)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def r2block2112 := (R2link (R2link (R2link (R2link r2p127 r2p128) r2p129) (R2link (R2link r2p130 r2p131) r2p132)) (R2link (R2link (R2link r2p133 r2p134) r2p135) (R2link r2p136 (R2link r2p137 r2p138))))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2ok2112 : R2good codes2112 r2block2112.2 := R2group codes2112 (R2link_ok (R2link_ok (R2link_ok (R2link_ok r2t127 r2t128) r2t129) (R2link_ok (R2link_ok r2t130 r2t131) r2t132)) (R2link_ok (R2link_ok (R2link_ok r2t133 r2t134) r2t135) (R2link_ok r2t136 (R2link_ok r2t137 r2t138)))) (by decide +kernel)
def sample2112 := r2block2112.2.1
def cert2112 := r2block2112.2.2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem pass2112 : verify sample2112 cert2112 = true := r2ok2112.2
def r2p139 := R2node (fromKeys 11 0x80378481c4200e21207188038c481d4200ea120758803ac481d8200ec) 0x1af66535ed4d7bf539bd4e60000000000000000009bb566ed5 4 0x260130282141
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t139 : R2ok r2p139 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p140 := R2node (fromKeys 10 0x401b2240da1006d09036c401b6240e010070090374401ba240de) 0xd577158f7563dfbb16eec595de35778fb995ee655af66 8 0x12489242bc15e11088383b6000
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t140 : R2ok r2p140 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p141 := R2node (fromKeys 11 0x583f00c1f8160fd0307e8903c4401e2240ef100778903c0401e0240d9) 0x1f9957e655ef157bc56357e8d5fa5ed697b5a6eea9bbab55dc 12 0xb805c02e021506603300be1690df86fc37e202
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t141 : R2ok r2p141 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p142 := R2node (fromKeys 8 0xb07c0183e02c1f2060f90b07d0183e82c1f6060fb) 0x4f7953de5f9ab3e6accd79735e5cac7f2b1f 12 0x46023011808c05782bc11808c046023015e0af
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t142 : R2ok r2p142 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p143 := R2node (fromKeys 12 0xb0890184482c1e4060f20b0798183cc2c1e8060f40b07a8183d42c1ee060f7) 0x8af7a2bde6a7b9a9ee97bca5ef2dd58f756373dc9cf72bd47af51e 6 0xee07703b81dc0ee1e1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t143 : R2ok r2p143 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p144 := R2node (fromKeys 8 0xb09181848c2c248061240b0928184942c24406122) 0xd2f4f4bd3716bdc5af5357d4d5f000000000 22 0x2c611e149865831817c0c6058c1a022c0cb03a84580ea0cf06744d60440cd01100ce067
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t144 : R2ok r2p144 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p145 := R2node (fromKeys 11 0x184642c2340611a0b08d81846c2c23a0611d0b08f0184782c23e0611f) 0x1d53797ace5eb38d5fa357e7a55de957b9ceae73af5a9bd6a6 0 0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t145 : R2ok r2p145 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p146 := R2node (fromKeys 8 0x308a85845c0c22e1611c0308e0584600c23016119) 0x3e563f958fb956ee55a5dda97769d537 13 0x1380c0060011608b099039404a025044809426400a
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t146 : R2ok r2p146 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p147 := R2node (fromKeys 18 0x1c260141360709b0504dc1c26e141380709c0504e41c27216129030948584a80c2541612b030958584500c22816115) 0x1cbba72ee8000000000000000000000000001d5e675799dea677a9bbca5ef29627f589fd40000 30 0xe01510a8832c1960cb06587301e023807803d81e0056078069027e01707182b041e00d0f207903080220110088044138
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t147 : R2ok r2p147 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p148 := R2node (fromKeys 11 0xa04f84c27c2813f1309f8a05004c2801412e070970504bc1c25e14130) 0x23bd68ef5b3f54cfd5338afce2bc0000000000000000000000 5 0x11d08e84dc26e070
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t148 : R2ok r2p148 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p149 := R2node (fromKeys 11 0x9851c5028426142140a189850c5028826144140a28985145028226141) 0x276b5f1e57c79595ade56b7d5f5357d4ce55f3957000000000 2 0x282141
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t149 : R2ok r2p149 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p150 := R2node (fromKeys 13 0x36175170ba8d85d85c2ec36177170bb8d85b45c2da3616b170b58d85b05c2d828147) 0x147f551fd73b3aceceb397ace5ebc5abf16afc4f5f13d6ef13bbc4e76b5 94 0x41a1eb070838404c0e107080981c20e113e89f42781eb13e89f42781eb0a005003d627d13e84f000c27d13e84f0140026013009843c21e09e087843c13c10f08782801e808509fc04c0f708509fc04c0f708505001ee27f13f809800c27f13f809814002601300981c20e101303841c202607083843d21e90f487a43d21e90f487a420205308084040a610111784c454c13110405902b8164
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t150 : R2ok r2p150 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p151 := R2node (fromKeys 8 0x1b0b80b85c06c2f02e1781b0b40b85a06c2d22e169) 0xed6b3b5ac6acf9ab3e9deaa77aacfcab3f2a 48 0x31818c0c6063031818c3561ab0d586ac2fc17e0bf05f85240780a201f856807807481e835618a0d586283561ab0d586ac35617e0bf05f82fc2ac03c03a40fc22511288940f41ab0c506ac3141ab
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t151 : R2ok r2p151 := R2node_ok _ _ _ _ (by decide +kernel)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def r2block2113 := (R2link (R2link (R2link (R2link r2p139 r2p140) (R2link r2p141 r2p142)) (R2link (R2link r2p143 r2p144) (R2link r2p145 r2p146))) (R2link (R2link r2p147 (R2link r2p148 r2p149)) (R2link r2p150 r2p151)))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2ok2113 : R2good codes2113 r2block2113.2 := R2group codes2113 (R2link_ok (R2link_ok (R2link_ok (R2link_ok r2t139 r2t140) (R2link_ok r2t141 r2t142)) (R2link_ok (R2link_ok r2t143 r2t144) (R2link_ok r2t145 r2t146))) (R2link_ok (R2link_ok r2t147 (R2link_ok r2t148 r2t149)) (R2link_ok r2t150 r2t151))) (by decide +kernel)
def sample2113 := r2block2113.2.1
def cert2113 := r2block2113.2.2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem pass2113 : verify sample2113 cert2113 = true := r2ok2113.2
def r2p152 := R2node (fromKeys 11 0xd061c70310341881c0c48d0624702fa3417d1c0bd8d05ec702f83417c) 0x27b9abd672f59cf54cfd533b947ee51fdec4f7b13d63eb58fa 5 0x240120090048024
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t152 : R2ok r2p152 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p153 := R2node (fromKeys 8 0x1a0c20e060868304381851a0c28e06186830c38187) 0xeae73d5a3f568ef59cbd67000030000e7b9a 11 0x61c01017c0cf85f033e0240120090048024
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t153 : R2ok r2p153 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p154 := R2node (fromKeys 11 0xe05f8682fc3817f1a0bf8e060068300381831a0c18e06046830238184) 0x329ebca7afe52bf94afea9cfaa73c573f15cfd59cf5673ab9c 2 0x30e252
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t154 : R2ok r2p154 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p155 := R2node (fromKeys 9 0x341911c0c90d0648703143418a1c0c58d062c703183418c) 0x3eb13d15ef457b99dea677a9774e5dd39d5ce7573 9 0x1b7012009004806b01200a83a01d0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t155 : R2ok r2p155 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p156 := R2node (fromKeys 10 0x683323818d1a0c68e06386831c3818f1a0c78e06406832038191) 0xf54cf7715ddc5400030000fcab3f2acddca77729feb13 9 0x2410880900481ee01207403a01d0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t156 : R2ok r2p156 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p157 := R2node (fromKeys 9 0x381a21a0d10e06586832c381971a0cb8e06606833038199) 0x37a9cdea700000000000000000037a9cdea73d533 8 0x92896424a2400a10508284142
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t157 : R2ok r2p157 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p158 := R2node (fromKeys 9 0x341931c0d30d069870346341a31c0d20d06907034a341a5) 0xfaa8feaa3715ddc5778aeee2bbbd7b535ed4 71 0x5083101880fa87d43101880fa83a01d01880c401200901880c400381d010f0120090090048012009001c0e807403a04941880c407381d00e80c4062039c0e80e784bc1d00e8074009004807d074080c04802415b0ad80b805c0e881b80dc05c02e074440a0d404b07b84b229b06a02584800ca
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t158 : R2ok r2p158 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p159 := R2node (fromKeys 11 0xf06c0743603819e1a0cf0e06546832a3819a1a0cd0e06706833838193) 0x1f9727e5c9573e55cf80000000016eec5bbb17d635f58c0000 3 0x5482a4142
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t159 : R2ok r2p159 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p160 := R2node (fromKeys 9 0x3a1ab1e0d60e86b0783663a1b31e0d70e86b87835e3a1af) 0x22bbb715f9c57e4e5f9397e53dcd4f7353d794f5e 9 0x2220028a9c1500a810002a01502b9
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t160 : R2ok r2p160 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p161 := R2node (fromKeys 17 0x81cf000e7820748003a4081d3000e9820750003a8081d5000ea8f06c4743623c1ad1d0d68f06a8743543c1ab) 0x26eea9bbabab1eeac794f9d53e763f728fdca6eea9bba80000000014f5e53d795d3b574ee2bbb 23 0x8c046023011808c046023011808c04602301187880fe0f2079015408e04702a811c08e1f7
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t161 : R2ok r2p161 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p162 := R2node (fromKeys 18 0x103be001df040eb80075c103b0001d8040ec80076410394001ca040e580072c10398001cc040e68007341039c001ce) 0x89fd627f572af9cabeaa77aa9def746bdd1a89ebe27af6b59dad6752bdd4af77e559f9567aa9deaa7 20 0xd007883c404902485d03c403a02001d03c01e00f007803c01e012e005814e0a7
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t162 : R2ok r2p162 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p163 := R2node (fromKeys 18 0x10374001ba040de0006f01037c001be040df8006fc10380001c0040e0800704103b8001dc040ee800774103bc001de) 0xee2d7b8b5bbc6aef1a95f5a57d651ddd4777f9c57e7157f589fd62577715ddcbde52f7945dd997766 12 0x9204902481240c30798230124092063431a118
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t163 : R2ok r2p163 := R2node_ok _ _ _ _ (by decide +kernel)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def r2block2114 := (R2link (R2link (R2link (R2link r2p152 r2p153) (R2link r2p154 r2p155)) (R2link (R2link r2p156 r2p157) r2p158)) (R2link (R2link (R2link r2p159 r2p160) r2p161) (R2link r2p162 r2p163)))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2ok2114 : R2good codes2114 r2block2114.2 := R2group codes2114 (R2link_ok (R2link_ok (R2link_ok (R2link_ok r2t152 r2t153) (R2link_ok r2t154 r2t155)) (R2link_ok (R2link_ok r2t156 r2t157) r2t158)) (R2link_ok (R2link_ok (R2link_ok r2t159 r2t160) r2t161) (R2link_ok r2t162 r2t163))) (by decide +kernel)
def sample2114 := r2block2114.2.1
def cert2114 := r2block2114.2.2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem pass2114 : verify sample2114 cert2114 = true := r2ok2114.2
def r2p164 := R2node (fromKeys 18 0x10386001c3040e20007101038a001c5040e300071810384001c2040da0006d01036c001b6040db8006dc10372001b9) 0x4ef993be6cac7f2b1f7aa9deaa7535ed4d7b6a6bda9afab4eead3b9bbaa6eea9577a55de72fc9cbf2 18 0x31e18f0bd887022c11608b05d82ec17608b05ec30c21c06d86d843817b
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t164 : R2ok r2p164 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p165 := R2node (fromKeys 17 0x21e3050f2008790143d2021e9050f58087ac143d8021ec040ed000768103b6001db040e380071c103ac001d6) 0x13d2fce55f395773755cdd5bf46afd1a953fa54feaa3dea8f7f547bd51e4f4bd3d2f6a6bda9af 16 0xc286141dc18f0c785d41dc1850c283b829023900104443c41dc
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t165 : R2ok r2p165 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p166 := R2node (fromKeys 14 0xc402221f20f0f9028794043ca0a1e6010f30287a0043d00a1e1010f0828788043c40a1e3) 0x5677ab9d6ae7594cef533be35ee8d7b9f5667d59b27e5c9f963cbd8f2f53d2f 38 0x1860140488244178091048813c11c08e047023811c08e0f107883c41e20f107883c41e20f107883c41e2086078c2180d80f1878c4480da11208901b40da
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t166 : R2ok r2p166 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p167 := R2node (fromKeys 18 0xc3f6161fc030fe0587e00c3f0161f9030fc8587f40c3fa161fe030ff0587fc0c3fe16200031000587e80c3f416201) 0x7745ec6b7b1adfd6a6f5a9aa8feaa3fb5ee2d7b8800070001e2d7b8b5eefc9cbf272655f9957d59de 6 0x1640b205b828c4e6173
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t167 : R2ok r2p167 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p168 := R2node (fromKeys 11 0xf88287c41616204031020588140c40a162060310305881c0c40e161fb) 0x600019d8be762f9abbc6aef000060001ab5bcad6f1dd17 0 0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t168 : R2ok r2p168 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p169 := R2node (fromKeys 9 0x4020d2010710083c8042a40216201089008488042640214) 0x1a97e7729d57bc000000000f7272f7326bcbba8ee 2 0x60be
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t169 : R2ok r2p169 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p170 := R2node (fromKeys 10 0x844484221f2110e10887484432422182110d90085c804204020c) 0x1af350000227770001c000600000000000001a97e 5 0x4e0658304024095
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t170 : R2ok r2p170 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p171 := R2node (fromKeys 9 0x1424a071250509e01c4f0142790713c9088a48444a42223) 0x25f9a97e69fab47ead00000000000006000000006 3 0x1940ca04d
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t171 : R2ok r2p171 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p172 := R2node (fromKeys 17 0xe2440a122838914284820e2410a11e8388f42847c0e23e0a11a8388d42848e0e2470a124038920284920e249) 0x227af8b7ae2deb8af7a2bde72fc9cbf20000000004eef13bbcb9c5ee7175bd716f5ced697b5a5 18 0x37424612a897448c246144897425619012b897425624614489741660b3
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t172 : R2ok r2p172 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p173 := R2node (fromKeys 17 0x1424e0712705093c1c49e14251071288509481c4a414253071298509401c4a0142400712005090c1c48614244) 0x2f51ebd47a35778d5de27af 12 0x2701382f417a09b84dc26e1370bd05e809c04e
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t173 : R2ok r2p173 := R2node_ok _ _ _ _ (by decide +kernel)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def r2block2115 := (R2link (R2link (R2link r2p164 r2p165) (R2link r2p166 r2p167)) (R2link (R2link (R2link r2p168 r2p169) (R2link r2p170 r2p171)) (R2link r2p172 r2p173)))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2ok2115 : R2good codes2115 r2block2115.2 := R2group codes2115 (R2link_ok (R2link_ok (R2link_ok r2t164 r2t165) (R2link_ok r2t166 r2t167)) (R2link_ok (R2link_ok (R2link_ok r2t168 r2t169) (R2link_ok r2t170 r2t171)) (R2link_ok r2t172 r2t173))) (by decide +kernel)
def sample2115 := r2block2115.2.1
def cert2115 := r2block2115.2.2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem pass2115 : verify sample2115 cert2115 = true := r2ok2115.2
def r2p174 := R2node (fromKeys 18 0x284ca0e2650a133038998284ce0e2670a1358389ac284da0e26d0a1370389b8284de0e26f0a1380389c0284e20e271) 0x0 18 0x1960cb065832c1960cb06f03781960cb065832c1960cb065832c1960cb
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t174 : R2ok r2p174 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p175 := R2node (fromKeys 18 0x284f40e27a0a13d8389ec284f80e27c0a13e8389f4284fc0e27e0a13f8389fc285000e2800a140838a04284c60e263) 0xef553bd545a57d695ff5a9bd6a699faa67ea000000000 10 0x1960cb065832c2a2151065832c1e40f2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t175 : R2ok r2p175 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p176 := R2node (fromKeys 18 0x8c53e4429f23150110a808c542442a10a1150388a8284560e22b0a1160388b02845a0e22d0a1178388bc2850a0e285) 0xaf2f2bcbcca3f728fdee55bb9564efd13bf46a6f5a9bd89ef627bdbe35af8d657c795f1e95eea57ba 16 0x12f83981c41c710c85582ac1c70800a205102880800a20510288
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t176 : R2ok r2p176 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p177 := R2node (fromKeys 10 0x8c5384429c2314b910a5c8c530442982314c910a648c53c4429e) 0xf354fcd535dcb9772edec4f7b13bf28efca34f59d3d67 0 0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t177 : R2ok r2p177 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p178 := R2node (fromKeys 9 0x442a323152110a908c54a442a52314d110a688c5364429b) 0x2c79797bca5ef297bca5ef2bbb52eed499abe66af 0 0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t178 : R2ok r2p178 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p179 := R2node (fromKeys 18 0x5457e302c0151600c0b0854584302c3151618c0b1054588302ae15157128aa894550482a724153118a8888544462a3) 0xe9cb800060001800060001baba3eae8c00060001800070001c00060001800000000327e5c9f96c797 18 0x2f40a614f81e424606407583ac0c816d07583ac24606414f8a7c0c816d
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t179 : R2ok r2p179 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p180 := R2node (fromKeys 17 0x302db1516d8c0b385459c302b1151588c0ad054568302b51515a8c0aec54576302bc1515e0c0af85457c302bf) 0x139bd4e6f62f738bdcc000000000000000000000000000000000001ddd477752a7e6a9f9ba72e 18 0x3ac28f0eb035c3ac1d70eb075c07603b0a0850405002806f03783d6147
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t180 : R2ok r2p180 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p181 := R2node (fromKeys 16 0x181630a8b18605902a2c8181648a8b24605942a2ca181658a8b2c605982a2cc1816c8a8b64605b42a2da) 0x4e6bd39aff5673d59cab39eace76a5f9a97e8bd7a2f5eef58bbd629f2767c9df5c5bd716 22 0x2be1460af85180e41ea04407a80b412002d01080b412002d01081aa1d801480a4052029
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t181 : R2ok r2p181 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p182 := R2node (fromKeys 16 0x1b17d8b8bec6c5f82e2fc191738b0b9c645c82c2e4181700a8b80605c22a2e1181710a8b88605be2a2df) 0x6a5dda9775747d5d1f7745ddd1797a7a5e9ebe64ef99300018000600018000652eed4bbb 22 0x2c42610b109884b626512d0a602c41d50b107544b6001135079c2061030dd82fc2c0160
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t182 : R2ok r2p182 := R2node_ok _ _ _ _ (by decide +kernel)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def r2block2116 := (R2link (R2link (R2link r2p174 r2p175) (R2link r2p176 (R2link r2p177 r2p178))) (R2link (R2link r2p179 r2p180) (R2link r2p181 r2p182)))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2ok2116 : R2good codes2116 r2block2116.2 := R2group codes2116 (R2link_ok (R2link_ok (R2link_ok r2t174 r2t175) (R2link_ok r2t176 (R2link_ok r2t177 r2t178))) (R2link_ok (R2link_ok r2t179 r2t180) (R2link_ok r2t181 r2t182))) (by decide +kernel)
def sample2116 := r2block2116.2.1
def cert2116 := r2block2116.2.2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem pass2116 : verify sample2116 cert2116 = true := r2ok2116.2
def r2p183 := R2node (fromKeys 13 0x2e2f21b17a0b8bd06c5ea2e2f51b17b0b8bd86c5ee2e2f71b17c8b8be46c5f42e2fa) 0x13d2f8f2f63cbd9ea7a7a9e717d5c5f589dde2777de35778d57f551fd54 8 0x12185c83d415503981cc0e6073
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t183 : R2ok r2p183 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p184 := R2node (fromKeys 11 0xd8c245c6123630a171850d8bbc5c5de362f0171780d8bc45c5e2362f2) 0x1c5f5717d5ad7c6b5f147f551fd5a9af6a6bd5f1e57c793d2f 18 0x52a1940d385643380a114a865034e1590cd828425c12e09704b825c12e
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t184 : R2ok r2p184 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p185 := R2node (fromKeys 12 0x1b1830b8c186c5d62e2eb1b1760b8bb06c5da2e2ed1b1838b8c1c6c6102e308) 0x4e6bd39af6bd99af6689dfa277e7a755e9d56b795ade5d539f54e7 12 0x81016c20405b09704b825c12e12988d45281c3
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t185 : R2ok r2p185 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p186 := R2node (fromKeys 9 0x2e3001b1808b8c046c6062e3031b1820b8c106c60a2e305) 0x1c577573f15cfcfac4feb13993f664fdf547bd51e 24 0x15485e45521c515685e446023011808c0066179019023406403215a85e457408d12585e456a179
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t186 : R2ok r2p186 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p187 := R2node (fromKeys 14 0x5c6343631b1718d8d8c485c62436313171898d8c505c628363151718a8d8bfc5c5fe36300) 0x77e88000500015cbf272fc9a9ee6a7b9cfaa73eaa27f589fd63d578f55dc577 2 0x3441a2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t187 : R2ok r2p187 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p188 := R2node (fromKeys 13 0x3630d171868d8c385c61c3630f171878d8c405c620363161718b0d8c5c5c62e3631a) 0x3cb93f2e4f352fcd4bddfa277e8a7a9e9ea79ad3d6b4f5ade56b795dfa2 0 0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t188 : R2ok r2p188 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p189 := R2node (fromKeys 18 0x6c6522e3291b1920b8c906c64a2e3251b1930b8c986c64e2e3271b18e8b8c746c63e2e31f1b1900b8c806c6182e30c) 0xbd47af51ef2b5bcad66a5f9a97e6aef1abbc4fdd13f74c9cbf272f4e7b939ee72f59cbd60001c0007 52 0xef07782c229a06485844020af0b58aa819216114d03242c22a505785ac3e80e00b089c81c016111482bc4521a50b605844f216c0b088a415e2290cb865c29812213a893824424e0f484882441e90f587ac3d41ea
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t189 : R2ok r2p189 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p190 := R2node (fromKeys 13 0x3a3321e1998e8ccc706543432a1c1958d0cac706583432c1c1968d0cb46c6502e328) 0x1f8ae9ee6a7b9a000000000000000000000000000000000000bde52f794 20 0xad05602b41581558aac1e613015183cc2ae14501d80ec1a20d10a1050811408a
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t190 : R2ok r2p190 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p191 := R2node (fromKeys 6 0x746b43c37c1d1be0f0d70746b83c332) 0xf16755f9c57e71d5bc756f1f8ae 48 0x6e027015e0af06e027015e0af05782bc15e0af0d786bc35e1af06e037015e0af06e036415e0af0c0854c15e0af05782bc3721fe0ff03b056e2b70ad06f42b41f81138ac81e613015183cc4ee278
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t191 : R2ok r2p191 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p192 := R2node (fromKeys 9 0x3c3561d1ab0f0d5c746ae3c3581d1ac0f0d64746b23c35a) 0x235af8d6bef4f4bd3d2a99faa67e3f728fdcbc59d 76 0x4e827413a0c6063031818c024012827413a09d11408a004802511408a0048024012009004802401200903e41f20f907c83e41f201200900480240120090048024043099003c1b20d906c835e1af0d786bc1b80dc05782bc3661b305782bc30215305782bc15e0af0fb07d815e0af0fb07d815e0af05782bc15e0af
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t192 : R2ok r2p192 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p193 := R2node (fromKeys 11 0xe8d40786a23a3511e1a90e8d48786a63a3531e1aa0e8d50786aa3a355) 0x3d6b4ee55bb9569d3d674f58d5de3577bd3d2f4f48bdce2f73 106 0x35805d00785f83e000f0120090048024012009004805d08807c001e024012009004802407d83ec1fe06804987082120fb0d803fc0d00930d806c036a0110da8a7053829c0da893c36a16f0e407203901c80e4049424a12509286d02381b40b7849424a12504c016430409805708982f00590c105e044c23c133027c2f02120c105e015c0ae04c084830409807202643301980f887c43e21f111580604a201c01200400480100120040048010
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t193 : R2ok r2p193 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p194 := R2node (fromKeys 11 0xf0d2c746963c34c1d1a60f0d347469a3c34e1d1a70f0d3c7469e3c350) 0x3cd5af35694f9d53e75599f5667f5f13d7c4e5ed697b5bd6b4 70 0x1882a208a05a845c2a208a02003a802d01685f83b4139012009004802401200900481100880768272024012009004802414e0a701fe1f204987104ec0830d803fc3e40930d806c038c0b805c03c44d229c00d093c1720b402281143fa1fd0b7849424a12509284d053811c073849424a125
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t194 : R2ok r2p194 := R2node_ok _ _ _ _ (by decide +kernel)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def r2block2117 := (R2link (R2link (R2link (R2link r2p183 r2p184) (R2link r2p185 r2p186)) (R2link (R2link r2p187 r2p188) r2p189)) (R2link (R2link (R2link r2p190 r2p191) r2p192) (R2link r2p193 r2p194)))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2ok2117 : R2good codes2117 r2block2117.2 := R2group codes2117 (R2link_ok (R2link_ok (R2link_ok (R2link_ok r2t183 r2t184) (R2link_ok r2t185 r2t186)) (R2link_ok (R2link_ok r2t187 r2t188) r2t189)) (R2link_ok (R2link_ok (R2link_ok r2t190 r2t191) r2t192) (R2link_ok r2t193 r2t194))) (by decide +kernel)
def sample2117 := r2block2117.2.1
def cert2117 := r2block2117.2.2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem pass2117 : verify sample2117 cert2117 = true := r2ok2117.2
def r2p195 := R2node (fromKeys 12 0x1e1a20e8d107868a3a3451e1a30e8d18786903a3481e1a48e8d24786943a34a) 0x77e51df948fd5a3f564f59d3d674fdd13f74f7353dcd4de2af78ab 20 0x1080840420210108084042021020810444c226035044c4c80f806401a847623f
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t195 : R2ok r2p195 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p196 := R2node (fromKeys 13 0x3a33d1e19f0e8cf87867e3a33f1e1a00e8d00786823a3411e1a10e8d08786863a343) 0x2e53bdeb8b7ae28f7aa3deadda9776a5faa73ea9c89fd627f55ebd17af4 1 0xaa
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t196 : R2ok r2p196 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p197 := R2node (fromKeys 15 0xf0cd87466c3c3371d19b8f0ce0746703c3391d19c8f0ce8746743c33b1d19d8f0cf0746783c33d) 0x13b3e4ecfa27af89ebf78eade3a93d674f59d477751ddfe72af9cabd6b4f5ad2e53b 69 0x1b10d887ec0cc06a0d886c44ce267035081840c25812207c43e21f10f881642ce1f1067097848826812206082ce18206703d43f225612208dc50006903481a40d206903486b435a06903481a40d206903486983d81b806101bc0de124092049024810511409d84ec12409204902480aa
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t197 : R2ok r2p197 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p198 := R2node (fromKeys 15 0xe8dc4786e43a3721e1ba0e8dd0786ea3a3751e1bb0e8dd8786ee3a3771e19a0e8cd07866a3a335) 0x2e73a99dea677a89ef627bd9577a55def33abccea8f55e3d576beb1afacab3f2acfc 76 0x11e814c47a05315f014c1a405315e814c1a60530e489501601c908c82c048a13e05800404a825405802d416a0b00a7853c16001000800401600b508c82c045022805808a04500b00e582740401cb11100802ce0b605b02d83ec16705b02d816c16a02901480a405202901480a405202901480a405202901480a4052
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t198 : R2ok r2p198 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p199 := R2node (fromKeys 13 0x3c36b1d1b58f0db0746d83c36d1d1b68f0db8746dc3c36f1d1b78f0dc0746e03c371) 0x25cfa973ebd6a6f5a99cb9772e5ee4fcb93f32f5ccbd723bba8eeeae73a 82 0x33001d12387fc53211b08d874c3a611b0cc076423611b08d8aa02362a808d846c20c198083025020c1980cc06603301d40698084042132099064814808108d045c33019205202043301060cc04181281060cc0888444222069841004202109904c83240a404084682641320c9029010211a145014c1a4053152014c1a605310a014c428053
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t199 : R2ok r2p199 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p200 := R2node (fromKeys 15 0xe8d8c786c83a3641e1b28e8d94786cc3a3661e1b38e8d9c786d03a3681e1b48e8da4786d43a36a) 0x2fca3f1677c59df13bbc4eefa3abe8eaed4bbb52e51ef547bdba35ee8d74e7d539f5 0 0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t200 : R2ok r2p200 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p201 := R2node (fromKeys 13 0x3c37d1d1be8f0d74746ba3c35e1d1af0f0d7c746be3c3601d1b00f0d88746c43c363) 0x378eade3a9adec6b7b2a7e6a9f9bcceaf33aa2ddd8b776fca3 2 0x1a20d1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t201 : R2ok r2p201 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p202 := R2node (fromKeys 6 0x787263a3931e1ca0e8e507872a3a395) 0x9dd5a77564f7b13dec7f295fca5 12 0x12009016001505802c016c0b00f782c01601ef
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t202 : R2ok r2p202 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p203 := R2node (fromKeys 1 0x3a391) 0x3bd2a 111 0x2c01600b00d486a435202b01580ac1e80f407a050c07003802a01500a805402a01500a8054108001c10e00702a01500a8054029814c0a615b0ad856c2b615b0ad856c2b6046023011808c15b0ad856c08c04602301182ca1650b285942ce1670b3859c08c046023011806a1670b3859c08c04602301182b615b0ad811808c04602303bc1de0ef023011808c046012009004805402a01500a805402a01500a80b605b02d816c0b005802c03521a90d480ac05602b
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t203 : R2ok r2p203 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p204 := R2node (fromKeys 1 0x3c391) 0x3bd2a 111 0x2c01600b00d486a435202b01580ac1e80f407a05dc06e03702a01500a805402a01500a8054003801c00e00702a01500a8054029814c0a615b0ad856c2b61670b3859c2ce046023011808c15b0ad856c08c04602301182b615b0ad856c2ce1670b3859c08c046023011806a1670b3859c08c04602301182b615b0ad811808c04602303bc1de0ef023011808c046012009004805402a01500a805402a01500a80b605b02d816c0b005802c03521a90d480ac05602b
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t204 : R2ok r2p204 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p205 := R2node (fromKeys 2 0x787203a390) 0x51ef547bd 32 0xf9889c3e62360288144026013009804c27602f0de06f008604300f007803c01e1110144444222111088827602f0de004c086013
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t205 : R2ok r2p205 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p206 := R2node (fromKeys 9 0x3a38b1e1c60e8e307871a3a38d1e1c70e8e387871e3a38f) 0x13fac7ee89fba2ed4bbb52e9ddca777255cf9573e 99 0x14c0a602401200900481ef0f780900480240f787bc04802401200903101880c406203101880c4062031018805802c004202101086203101880c406200a605301200900480240a6809029a0241540090034024154009027602400d009048002400d009040e0240d9061c19e05202901483641890d9061c19e052029014819a18902d816c19c05a02d03380b605b06701680b40ce05582ac1560ab05582ac1560ab
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t206 : R2ok r2p206 := R2node_ok _ _ _ _ (by decide +kernel)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def r2block2118 := (R2link (R2link (R2link (R2link r2p195 r2p196) r2p197) (R2link r2p198 r2p199)) (R2link (R2link (R2link r2p200 r2p201) (R2link r2p202 r2p203)) (R2link (R2link r2p204 r2p205) r2p206)))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2ok2118 : R2good codes2118 r2block2118.2 := R2group codes2118 (R2link_ok (R2link_ok (R2link_ok (R2link_ok r2t195 r2t196) r2t197) (R2link_ok r2t198 r2t199)) (R2link_ok (R2link_ok (R2link_ok r2t200 r2t201) (R2link_ok r2t202 r2t203)) (R2link_ok (R2link_ok r2t204 r2t205) r2t206))) (by decide +kernel)
def sample2118 := r2block2118.2.1
def cert2118 := r2block2118.2.2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem pass2118 : verify sample2118 cert2118 = true := r2ok2118.2
def r2p207 := R2node (fromKeys 2 0x747143c38b) 0x9f3a93fac 95 0x8f847c10611f08f820c057083026820c222111041844422208307bc3241ef0f784a03de1920cc84a02502220c9065444412806e014c0a602401200900481f10f8809004802413f003004802401200903101880c406203101880c4062031018805802c004202101086203101880c406200a6053012009004802409d809003402403e00900340240fd00902760240a6809048002400d00900d8024
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t207 : R2ok r2p207 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p208 := R2node (fromKeys 4 0x1d1cc8f0e24747123c38a) 0xd157faceceb3b27cea 48 0x1200900480240120090048024012009004802401100880440220938418252106063831c20c20a105041818e0c7083089844c1060638664250128063864832a20a09403704621920ca88c42500dc
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t208 : R2ok r2p208 := R2node_ok _ _ _ _ (by decide +kernel)
def r2p209 := R2node (fromKeys 15 0xf0e68747343c37f1d1bf8f0e08747043c3791d1bc8f0de8746f43c3971d1cb8f0e60747303c399) 0x235778d5ddd8be762f8000000000000000003357ccd5f1397e4e5fb455f 56 0x53029843e21f03b01d81e40f207903c81600ae05802c01600b005802c01600b005802c01600b005802c015c0b005802c01600b005802c01600b005802c01600b00120090048024012009004802401200900480240110088044022
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2t209 : R2ok r2p209 := R2node_ok _ _ _ _ (by decide +kernel)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def r2block2119 := (R2link (R2link r2p207 r2p208) r2p209)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem r2ok2119 : R2good codes2119 r2block2119.2 := R2group codes2119 (R2link_ok (R2link_ok r2t207 r2t208) r2t209) (by decide +kernel)
def sample2119 := r2block2119.2.1
def cert2119 := r2block2119.2.2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem pass2119 : verify sample2119 cert2119 = true := r2ok2119.2
end DiffWalk.Pruned
namespace DiffWalk.Cat.Fast
open Pruned
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2111 : zip codes2111 sample2111 = true := r2ok2111.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2112 : zip codes2112 sample2112 = true := r2ok2112.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2113 : zip codes2113 sample2113 = true := r2ok2113.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2114 : zip codes2114 sample2114 = true := r2ok2114.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2115 : zip codes2115 sample2115 = true := r2ok2115.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2116 : zip codes2116 sample2116 = true := r2ok2116.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2117 : zip codes2117 sample2117 = true := r2ok2117.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2118 : zip codes2118 sample2118 = true := r2ok2118.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2119 : zip codes2119 sample2119 = true := r2ok2119.1
end DiffWalk.Cat.Fast

namespace DiffWalk.Pruned
def AllData := (((sample2111 ++ sample2112) ++ (sample2113 ++ sample2114)) ++ ((sample2115 ++ sample2116) ++ (sample2117 ++ (sample2118 ++ sample2119))))
theorem AllVerified : Closed AllData :=
  (combine (combine (combine (close pass2111) (close pass2112)) (combine (close pass2113) (close pass2114))) (combine (combine (close pass2115) (close pass2116)) (combine (close pass2117) (combine (close pass2118) (close pass2119)))))
end DiffWalk.Pruned
namespace DiffWalk.Cat.Fast
open Pruned
theorem coversAll : zip Codes AllData = true :=
  (append (append (append success2111 success2112) (append success2113 success2114)) (append (append success2115 success2116) (append success2117 (append success2118 success2119))))
end DiffWalk.Cat.Fast

section
namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local J.Cut.Graph
open J.Cut.Ordered.Two.Local.GraphTable
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem graph_sound (t : Nat) : (graph t).Sound := by
  unfold graph
  split
  · exact sound0
  split
  · exact sound1
  split
  · exact sound2
  exact sound5
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem graph_full (t : Nat) :
    (graph t).allCliques 3 = (listTab t).triples ∧
    (graph t).allCliques 4 = (listTab t).quads := by
  unfold graph listTab
  split
  · exact ⟨all0_3,all0_4⟩
  split
  · exact ⟨all1_3,all1_4⟩
  split
  · exact ⟨all2_3,all2_4⟩
  exact ⟨all5_3,all5_4⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
def Cross (u v m : Nat) :=
  ∀ i < 5, ∀ j < 5,
    compatible i (col u i) (J.Cut.Ordered.Two.Local.level m (sym u i)) j (col v j) (2*sym v j+1) = true
variable {G F : GraphTable} {B : Masks} {m x y : Nat}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem bounded (a : G.Sound) (hx : x < G.n) :
    ∀ i < 5, col (G.get x) i < 5 ∧ sym (G.get x) i < 5 := by
  have p := a.rows
  simp only [checkRows,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at p
  exact fun _ hi => (p x hx _ hi).1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem cross_bit (a : G.Sound) (b : F.Sound) (ok : test B F = true)
    (vm : ValidMap m) (hx : x < G.n) (hy : y < F.n)
    (h : Cross (G.get x) (F.get y) m) :
    (adjacent B F.n m (G.get x)).testBit y = true := by
  have rows := b.rows
  simp only [checkRows,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq] at rows
  simp only [test,List.all_eq_true,List.mem_range,beq_iff_eq] at ok
  have step (i : Nat) (hi : i < 5) : (item B F.n m (G.get x) i).testBit y = true := by
    have acc (j : Nat) (hj : j < 5) :
        (acceptAt F i (col (G.get x) i) (J.Cut.Ordered.Two.Local.level m (sym (G.get x) i)) j).testBit y = true := by
      obtain ⟨⟨hc,hs⟩,hr⟩ := rows y hy j hj
      unfold acceptAt
      apply union_mem hc
      apply union_mem hs
      rw [if_pos (h i hi j hj)]
      exact hr
    unfold item
    have pr := bounded a hx i hi
    rw [ok _ hi _ pr.1 _ (vm _ pr.2)]
    simp only [expectAt,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨⟨⟨acc 0 (by decide),acc 1 (by decide)⟩,acc 2 (by decide)⟩,
      acc 3 (by decide)⟩,acc 4 (by decide)⟩
  simp only [adjacent,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨⟨⟨step 0 (by decide),step 1 (by decide)⟩,step 2 (by decide)⟩,
    step 3 (by decide)⟩,step 4 (by decide)⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem common_small (xs : List Nat) :
    common B G F m xs < 2^F.n := by
  induction xs with
  | nil => exact initial_lt
  | cons x xs ih => rw [common]; exact Nat.lt_of_le_of_lt Nat.and_le_right ih
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem pairs_mem {L R : List Nat} {d : Nat}
    (a : G.Sound) (b : F.Sound) (ok : test B F = true)
    (l : G.Clique L) (r : F.Clique R)
    (hd : R.length = d) (vm : ValidMap m)
    (h : ∀ i ∈ L, ∀ j ∈ R, Cross (G.get i) (F.get j) m)
    {T : List (List Nat)} (ht : L ∈ T) : (L,R) ∈ pairs B G F m d T := by
  refine List.mem_flatMap.mpr ⟨L,ht,List.mem_map.mpr ⟨R,?_,rfl⟩⟩
  apply r.visit b hd (common_small _)
  intro j hj
  have step (S : List Nat) (hs : ∀ i ∈ S, i ∈ L) :
      (common B G F m S).testBit j = true := by
    induction S with
    | nil =>
      rw [common,GraphTable.initial,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact r.bounds j hj
    | cons i S ih =>
      rw [common,Nat.testBit_and,Bool.and_eq_true]
      have hi := hs i (by simp)
      exact ⟨cross_bit a b ok vm (l.bounds i hi) (r.bounds j hj) (h i hi j hj),
        ih (fun k hk => hs k (List.mem_cons_of_mem _ hk))⟩
  exact step L (fun _ h' => h')
variable {a b : Wing} {L R : List Nat} {M : Nat → Masks}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem respected (h : respects a b = true) : ValidMap a.cross := by
  intro i hi
  have v := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at v
  exact of_decide_eq_true v.1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem joins_mem (ok : ∀ t, test (M t) (graph t) = true)
    (ab : respects a b = true) (ba : respects b a = true)
    (l : a.g.Clique L) (r : b.g.Clique R)
    (sz : L.length + R.length = 6) (lo : 2 ≤ R.length) (hi : R.length ≤ 4)
    (lr : ∀ i ∈ L, ∀ j ∈ R, Cross (a.g.get i) (b.g.get j) a.cross)
    (rl : ∀ j ∈ R, ∀ i ∈ L, Cross (b.g.get j) (a.g.get i) b.cross) :
    (L,R) ∈ joined M a b := by
  have u : a.g.Sound := graph_sound a.t
  have v : b.g.Sound := graph_sound b.t
  have t₁ : a.g.allCliques 3 = a.c.triples := (graph_full a.t).1
  have t₂ : a.g.allCliques 4 = a.c.quads := (graph_full a.t).2
  have t₃ : b.g.allCliques 4 = b.c.quads := (graph_full b.t).2
  rw [joined,List.mem_append,List.mem_append]
  rcases (show R.length = 2 ∨ R.length = 3 ∨ R.length = 4 by omega) with e|e|e
  · right
    exact pairs_mem u v (ok _) l r e (respected ab) lr (by rw [← t₂]; exact l.all u (by omega))
  · left; right
    exact pairs_mem u v (ok _) l r e (respected ab) lr (by rw [← t₁]; exact l.all u (by omega))
  left; left
  exact List.mem_map.mpr ⟨(R,L),pairs_mem v u (ok _) r l (by omega) (respected ba) rl
    (by rw [← t₃]; exact r.all v e),rfl⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem scan_hit {ms cs gs : List Nat} (ok : scan ms cs gs = true)
    (hm : m ∈ ms) :
    (∃ r, rect m r = true) ∨ skipA m = true ∨ (∃ n ∈ gs, ∃ c, aligns m n c = true) := by
  induction ms generalizing cs gs with
  | nil => simp at hm
  | cons x ms ih =>
    cases cs with
    | nil => simp [scan] at ok
    | cons c cs =>
      by_cases hc : c < 262144
      · by_cases hs : skipA x = true
        · simp only [scan,hc,hs,↓reduceIte] at ok
          rcases List.mem_cons.mp hm with h|h
          · subst m; exact .inr (.inl hs)
          exact ih ok h
        · cases gs with
          | nil => simp [scan,hc,hs] at ok
          | cons n ns =>
            simp only [scan,hc,hs,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at ok
            rcases List.mem_cons.mp hm with h|h
            · subst m; exact .inr (.inr ⟨n,List.mem_cons_self,c,ok.1⟩)
            rcases ih ok.2 h with f|sk|⟨k,hk,g⟩
            · exact .inl f
            · exact .inr (.inl sk)
            exact .inr (.inr ⟨k,List.mem_cons_of_mem _ hk,g⟩)
      simp only [scan,hc,↓reduceIte,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hm with h|h
      · subst m; exact .inl ⟨square c,ok.1⟩
      exact ih ok.2 h
end J.Cut.Projected.Batch2
namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local J.Cut.Graph
open J.Cut.Ordered.Two.Local.GraphTable
open Projection Function Finset
open scoped Classical
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
abbrev Symbols := H → I → I
structure Proper (a : Wing) (d : Nat) : Prop where
  kind : a.t = 0 ∨ a.t = 1 ∨ a.t = 2 ∨ a.t = 5
  labels : (List.range 5).map a.code = ((hist d).erase a.u).erase a.v
  inc : ∀ i < 5, ∀ j < 5, i < j → a.lift i < a.lift j
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem proper {a : Wing} {d : Nat} (ok : a.valid d = true) : Proper a d := by
  simp only [Wing.valid,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Proper.order {a : Wing} {d : Nat} (z : Proper a d)
    {i j : Nat} (hi : i < 5) (hj : j < 5) :
    a.lift i ≤ a.lift j ↔ i ≤ j := by
  rcases lt_trichotomy i j with e|e|e
  · have := z.inc _ hi _ hj e
    omega
  · subst j; simp
  have := z.inc _ hj _ hi e
  omega
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Wing.col5 (a : Wing) : I := if a.outer then 5 else 6
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Wing.col6 (a : Wing) : I := if a.outer then 6 else 5
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Wing.Uses (a : Wing) (p : Fam) (h : H) :=
  p h 5 = a.col5 ∧ p h 6 = a.col6
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Wing.Ends (a : Wing) (s : Symbols) (h : H) :=
  (s h 5).val = a.u ∧ (s h 6).val = a.v
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Histogram (d : I) (s : Symbols) :=
  ∀ h, ∃ q : Equiv.Perm I, ∀ i, s h i = J.Cut.Projected.level d (q i)
structure Setup (z : Scene) (p : Fam) (s : Symbols) (d : I) : Prop where
  a : Proper z.a d.val
  b : Proper z.b d.val
  ab : respects z.a z.b = true
  ba : respects z.b z.a = true
  both : ∀ h, z.a.Uses p h ∨ z.b.Uses p h
  left : ∀ h, z.a.Uses p h → z.a.Ends s h
  right : ∀ h, z.b.Uses p h → z.b.Ends s h
  total : (univ.filter (z.a.Uses p)).card + (univ.filter (z.b.Uses p)).card = 6
  lo : 2 ≤ (univ.filter (z.b.Uses p)).card
  hi : (univ.filter (z.b.Uses p)).card ≤ 4
structure Inventory (D : List Scene) : Prop where
  all : D.map Scene.key = keys
  valid : D.all Scene.valid = true
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Inventory.find {D : List Scene} (iv : Inventory D)
    (d a b c e : I) (ord : allowed d.val a.val b.val c.val e.val = true) :
    ∃ z ∈ D, z.key = (d.val,a.val,b.val,c.val,e.val) := by
  have hm : (d.val,a.val,b.val,c.val,e.val) ∈ keys :=
    List.mem_flatMap.mpr ⟨d.val,List.mem_range.mpr d.isLt,
    List.mem_flatMap.mpr ⟨a.val,List.mem_range.mpr a.isLt,
    List.mem_flatMap.mpr ⟨b.val,List.mem_range.mpr b.isLt,
    List.mem_flatMap.mpr ⟨c.val,List.mem_range.mpr c.isLt,
    List.mem_filterMap.mpr ⟨e.val,List.mem_range.mpr e.isLt,if_pos ord⟩⟩⟩⟩⟩
  rw [← iv.all] at hm
  exact List.mem_map.mp hm
variable {p : Fam} {s : Symbols} {d : I} {D : List Scene}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem admissible (levels : Histogram d s) (pair : Classes p)
    (hd : d.val < 3)
    {a b c e : I} (ab : a < b) (ac : a < c) (be : b < e) (ce : c < e)
    (kind : ∀ h, (p h 5 = 5 ∧ p h 6 = 6 ∧ s h 5 = a ∧ s h 6 = e) ∨
      (p h 5 = 6 ∧ p h 6 = 5 ∧ s h 5 = b ∧ s h 6 = c)) :
    allowed d.val a.val b.val c.val e.val = true := by
  let U := univ.filter fun h => p h 5 = 5
  have sizes : 2 ≤ U.card ∧ U.card ≤ 4 := pair
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < U.card by omega)
  have count : (univ \ U).card = 6 - U.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (univ \ U).card by omega)
  have left := (kind h).resolve_right (fun bad =>
    (show (5:I) ≠ 6 by decide) ((mem_filter.mp hh).2.symm.trans bad.1))
  have right := (kind k).resolve_left (fun bad =>
    (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _,bad.1⟩))
  obtain ⟨q,qs⟩ := levels h
  obtain ⟨u,us⟩ := levels k
  have final : ∀ d i : I, (J.Cut.Projected.level d i).val < 6 ∨ d.val = 6 := by decide
  have tie : ∀ d i j : I, i ≠ j → J.Cut.Projected.level d i = J.Cut.Projected.level d j →
      J.Cut.Projected.level d i = d := by decide
  refine decide_eq_true ⟨hd,ab,ac,be,ce,?_,?_⟩
  · rw [← right.2.2.1,← right.2.2.2,us,us]
    by_cases z : J.Cut.Projected.level d (u 5) = J.Cut.Projected.level d (u 6)
    · exact .inr (congrArg Fin.val (tie d _ _ (u.injective.ne (by decide)) z))
    exact .inl (fun e => z (Fin.ext e))
  rw [← left.2.2.2,qs]
  exact final _ _
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Inventory.choose (iv : Inventory D) (f : Profile 5 p s) (pair : Classes p)
    (hd : d.val < 3)
    (levels : Histogram d s) : ∃ z ∈ D, Setup z p s d := by
  obtain ⟨a,b,c,e,ab,ac,be,ce,kind⟩ := f.small_pair pair
  obtain ⟨z,hz,eq⟩ := iv.find d a b c e (admissible levels pair hd ab ac be ce kind)
  have ok := List.all_eq_true.mp iv.valid z hz
  simp only [Scene.key,Prod.mk.injEq] at eq
  simp only [Scene.valid,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨outer,inner⟩,v₁⟩,v₂⟩,lr⟩,rl⟩ := ok
  have inner' : z.b.outer = false := by
    cases h : z.b.outer
    · rfl
    rw [h] at inner
    contradiction
  rw [eq.1] at v₁ v₂
  have first (h) : z.a.Uses p h ↔ p h 5 = 5 := by
    simp only [Wing.Uses,Wing.col5,Wing.col6,outer,if_true]
    refine ⟨And.left,fun g => ⟨g,?_⟩⟩
    exact ((kind h).resolve_right (fun b =>
      (show (5:I) ≠ 6 by decide) (g.symm.trans b.1))).2.1
  have last (h) : z.b.Uses p h ↔ ¬ p h 5 = 5 := by
    simp only [Wing.Uses,Wing.col5,Wing.col6,inner',Bool.false_eq_true,if_false]
    exact ⟨fun g k => (show (5:I) ≠ 6 by decide) (k.symm.trans g.1),
      fun k => ((kind h).resolve_left (fun g => k g.1)).imp id And.left⟩
  have left : univ.filter (z.a.Uses p) = univ.filter fun h => p h 5 = 5 := by
    ext h; simp only [mem_filter,first]
  have right : univ.filter (z.b.Uses p) = univ.filter fun h => ¬p h 5 = 5 := by
    ext h; simp only [mem_filter,last]
  have tot := card_filter_add_card_filter_not (s := (univ : Finset H)) (fun h => p h 5 = 5)
  rw [card_univ,Fintype.card_fin] at tot
  change 2 ≤ (univ.filter fun h => p h 5 = 5).card ∧
    (univ.filter fun h => p h 5 = 5).card ≤ 4 at pair
  refine ⟨z,hz,proper v₁,proper v₂,lr,rl,?_,?_,?_,by rw [left,right];exact tot,
    by rw [right];omega,by rw [right];omega⟩
  · intro h
    rw [first,last]
    exact em _
  · intro h hh
    have u := (kind h).resolve_right (fun g =>
      (show (5:I) ≠ 6 by decide) (((first h).mp hh).symm.trans g.1))
    rw [Wing.Ends,eq.2.1,eq.2.2.2.2,u.2.2.1,u.2.2.2]
    exact ⟨rfl,rfl⟩
  intro h hh
  have u := (kind h).resolve_left (fun g => (last h).mp hh g.1)
  rw [Wing.Ends,eq.2.2.1,eq.2.2.2.1,u.2.2.1,u.2.2.2]
  exact ⟨rfl,rfl⟩
end J.Cut.Projected.Batch2
namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local
open J.Cut.Ordered.Two.Local.GraphTable
open Projection Function
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def packFive : List ℕ → ℕ
  | [] => 0
  | x::xs => x + 8*packFive xs
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem pack_lt {L : List ℕ} (h : ∀ x ∈ L, x < 8) : packFive L < 8^L.length := by
  induction L with
  | nil => decide
  | cons x L ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [packFive,List.length_cons,pow_succ]
    omega
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem pack_get {L : List ℕ} (h : ∀ x ∈ L, x < 8) {k : ℕ} (hk : k < L.length) :
    coord (packFive L) k = L[k] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons x L ih =>
    have a := h x (by simp)
    cases k with
    | zero => simp [coord,packFive,Nat.mod_eq_of_lt a]
    | succ k =>
      rw [List.getElem_cons_succ,← ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by simpa using hk)]
      simp only [coord,packFive,Nat.shiftRight_eq_div_pow]
      rw [Nat.mul_succ 3 k,pow_add,Nat.mul_comm _ (2^3),← Nat.div_div_eq_div_mul]
      have e : (x + 8 * packFive L) / 2^3 = packFive L := by omega
      rw [e]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem union_exists {f : ℕ → ℕ} {n j : ℕ} (b : (union f n).testBit j = true) :
    ∃ i < n, (f i).testBit j = true := by
  induction n with
  | zero => simp [union] at b
  | succ n ih =>
    rw [union,Nat.testBit_or,Bool.or_eq_true] at b
    rcases b with e|e
    · obtain ⟨i,hi,h⟩ := ih e
      exact ⟨i,by omega,h⟩
    exact ⟨n,by omega,e⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def Increases (p s : ℕ) :=
  ∀ i < 5, ∀ j < 5, i < j → coord p i < coord p j → coord s i < coord s j
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem increases_mask {p s : ℕ} (h : Increases p s) : ups p &&& ups s = ups p := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_and]
  by_cases b : (ups p).testBit r = true
  · have z : (ups s).testBit r = true := by
      obtain ⟨i,hi,k⟩ := union_exists b
      obtain ⟨j,hj,w⟩ := union_exists k
      split at w
      · rename_i e
        apply union_mem hi
        apply union_mem hj
        rw [if_pos ⟨e.1,h _ hi _ hj e.1 e.2⟩]
        exact w
      simp at w
    rw [b,z]; decide
  simp [b]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem enumerate_mem {p s : ℕ} {P S : List ℕ}
    (hp : p ∈ P) (hs : s ∈ S) (h : Increases p s) :
    p+32768*s ∈ enumerate P S :=
  List.mem_flatMap.mpr ⟨s,hs,List.mem_filterMap.mpr ⟨p,hp,if_pos (increases_mask h)⟩⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def complete (t : ℕ) (L : List ℕ) :=
  (List.range 5).permutations'.all fun xs => L.contains (packFive (xs.map (locals t)))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem complete_mem {t : ℕ} {L : List ℕ} (h : complete t L = true) {xs : List ℕ}
    (p : xs.Perm (List.range 5)) : packFive (xs.map (locals t)) ∈ L := by
  have b := List.all_eq_true.mp h xs (List.mem_permutations'.mpr p)
  exact List.contains_iff_mem.mp b
structure Atlas (G : GraphTable) (t : ℕ) (P S : List ℕ) : Prop where
  ok : G.Sound
  pp : complete 5 P = true
  ss : complete t S = true
  table : (List.range G.n).map G.get = enumerate P S
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem Atlas.find {G : GraphTable} {t : ℕ} {P S : List ℕ} (A : Atlas G t P S)
    {p s : List ℕ} (hp : p.Perm (List.range 5)) (hs : s.Perm (List.range 5))
    (inc : Increases (packFive p) (packFive (s.map (locals t)))) :
    ∃ i < G.n, G.get i = packFive p + 32768*packFive (s.map (locals t)) := by
  have e : p.map (locals 5) = p := by
    refine (List.map_congr_left ?_).trans (List.map_id p)
    intro j hj
    have w := List.mem_range.mp (hp.mem_iff.mp hj)
    exact if_neg (by omega)
  have pp := complete_mem A.pp hp
  rw [e] at pp
  have m := enumerate_mem pp (complete_mem A.ss hs) inc
  rw [← A.table] at m
  obtain ⟨i,hi,z⟩ := List.mem_map.mp m
  exact ⟨i,List.mem_range.mp hi,z⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def start (i : Fin 5) : I := ⟨i.val,by omega⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem start_inj : Injective start := fun i j e => Fin.ext (show (start i).val = (start j).val from congrArg Fin.val e)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def seq5 (σ : Equiv.Perm (Fin 5)) := List.ofFn fun i => (σ i).val
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem seq_perm (σ : Equiv.Perm (Fin 5)) : (seq5 σ).Perm (List.range 5) := by
  have e : List.ofFn (@Fin.val 5) = List.range 5 := by decide
  rw [← e]
  exact σ.ofFn_comp_perm Fin.val
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem seq_get (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    coord (packFive (seq5 σ)) i.val = (σ i).val := by
  have b : ∀ x ∈ seq5 σ, x < 8 := fun _ hx => (List.mem_range.mp
    ((seq_perm σ).mem_iff.mp hx)).trans (by decide)
  rw [pack_get b (k:=i.val) (by simpa only [seq5,List.length_ofFn] using i.isLt)]
  fin_cases i <;> rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem digits_lt {L : List ℕ} {w : ℕ} (h : ∀ x ∈ L, x < 2^w) :
    digits w L < 2^(w * L.length) := by
  induction L with
  | nil => simp [digits]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))
    rw [digits,List.length_cons,Nat.mul_succ,pow_add,mul_comm (2^(w*xs.length)) _]
    have d := Nat.mul_le_mul_left (2^w) b
    calc x + 2^w * digits w xs < 2^w + 2^w * digits w xs := Nat.add_lt_add_right a _
         _ = 2^w * (digits w xs + 1) := by ring
         _ ≤ _ := d
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem digits_get {L : List ℕ} {w k : ℕ} (h : ∀ x ∈ L, x < 2^w) (hk : k < L.length) :
    digits w L / 2^(w*k) % 2^w = L[k] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    have a := h x (by simp)
    cases k with
    | zero => simp [digits,Nat.mod_eq_of_lt a]
    | succ k =>
      rw [List.getElem_cons_succ,digits,Nat.mul_succ,pow_add,Nat.mul_comm _ (2^w),
        ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt a,zero_add]
      exact ih (fun u hu => h _ (List.mem_cons_of_mem _ hu)) (by simpa using hk)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem message_member (L : List ℕ) (size : L.length = 6)
    (b : ∀ x ∈ L, x < 2^42) {x : ℕ} (hx : x ∈ L) :
    ∃ j : H, ∀ i : I, (digits 42 L >>> (6*(7*j.val+i.val))) % 64 = x / 2^(6*i.val) % 64 := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  have z := digits_get b hj
  refine ⟨⟨j,by omega⟩,fun i => ?_⟩
  change (digits 42 L >>> (6*(7*j+i.val))) % 64 = _
  rw [Nat.shiftRight_eq_div_pow,show 6*(7*j+i.val) = 42*j+6*i.val by omega,pow_add,
    ← Nat.div_div_eq_div_mul,← z]
  have div : 2^(6*i.val)*64 ∣ 2^42 := by
    rw [show 64 = 2^6 by decide,← pow_add]
    exact pow_dvd_pow _ (by omega)
  have lookup (y : ℕ) : y / 2^(6*i.val) % 64 = y % 2^42 / 2^(6*i.val) % 64 := by
    rw [← Nat.mod_mul_right_div_self y,← Nat.mod_mul_right_div_self (y % 2^42),Nat.mod_mod_of_dvd _ div]
  exact lookup _
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem perm5_complete : complete 5 perm5 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem atlas5 : Atlas tab5 5 perm5 perm5 := by
  exact ⟨sound5,perm5_complete,by decide +kernel,enumeration5⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem atlas0 : Atlas tab0 0 perm5 perm0 := by
  exact ⟨sound0,perm5_complete,by decide +kernel,enumeration0⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem atlas1 : Atlas tab1 1 perm5 perm1 := by
  exact ⟨sound1,perm5_complete,by decide +kernel,enumeration1⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem atlas2 : Atlas tab2 2 perm5 perm2 := by
  exact ⟨sound2,perm5_complete,by decide +kernel,enumeration2⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def codes (t : ℕ) := if t = 0 then perm0 else if t = 1 then perm1 else
  if t = 2 then perm2 else perm5
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem atlas {t : ℕ} (h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 5) :
    Atlas (graph t) t perm5 (codes t) := by
  rcases h with rfl|rfl|rfl|rfl
  · exact atlas0
  · exact atlas1
  · exact atlas2
  exact atlas5
end J.Cut.Projected.Batch2
namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local J.Cut.Graph
open J.Cut.Ordered.Two.Local.GraphTable
open Projection Function Finset
open scoped Classical
variable {p : Fam} {s : Symbols} {d : I} {a b : Wing} {h k : H}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def front (v : I → I) := List.ofFn fun i : Fin 5 => (v (start i)).val
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem prefix_hist (levels : Histogram d s) (ends : a.Ends s h) :
    (front (s h)).Perm (((hist d.val).erase a.u).erase a.v) := by
  obtain ⟨q,eq⟩ := levels h
  let f (i : I) := (J.Cut.Projected.level d i).val
  have hist_eq : List.ofFn f = hist d.val := by
    unfold f
    fin_cases d <;> decide
  have perm : (List.ofFn (fun i : I => (s h i).val)).Perm (hist d.val) := by
    have e : (fun i : I => (s h i).val) = f ∘ q := funext fun i => congrArg Fin.val (eq i)
    rw [e,← hist_eq]
    exact q.ofFn_comp_perm f
  have form : List.ofFn (fun i : I => (s h i).val) =
      front (s h) ++ [a.u,a.v] := by
    rw [← ends.1,← ends.2]
    rfl
  rw [form] at perm
  have r : (a.u :: a.v :: front (s h)).Perm (hist d.val) :=
    (List.perm_append_comm (l₁:=[a.u,a.v]) (l₂:=front (s h))).trans perm
  exact (List.cons_perm_iff_perm_erase.mp (List.cons_perm_iff_perm_erase.mp r).2).2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem lift_perm {xs zs : List Nat} {F : Nat → Nat} (x : xs.Perm (zs.map F)) :
    ∃ ys : List Nat, xs = ys.map F ∧ ys.Perm zs := by
  have eq := congrFun (congrFun (List.eq_map_comp_perm F) xs) zs
  exact Eq.mpr eq x
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem row_perm (f : Profile 5 p s) (h : H) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i, (σ i).val = (p h (start i)).val := by
  let g (i : Fin 5) : Fin 5 := ⟨(p h (start i)).val,(f.cut h _).mpr i.isLt⟩
  have inj : Injective g := by
    intro i j eq
    apply start_inj
    apply (p h).injective
    exact Fin.ext (show (g i).val = (g j).val from congrArg Fin.val eq)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj),fun _ => rfl⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem compact {xs : List Nat} (a : Wing) (v : I → I)
    (perm : xs.Perm (List.range 5)) (eq : front v = xs.map a.code)
    (i : Fin 5) :
    coord (packFive (xs.map (locals a.t))) i.val < 5 ∧
      a.lift (coord (packFive (xs.map (locals a.t))) i.val) = (v (start i)).val := by
  have small : ∀ x ∈ xs.map (locals a.t), x < 5 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hy' := List.mem_range.mp (perm.mem_iff.mp hy)
    unfold locals
    split <;> omega
  have len : xs.length = 5 := perm.length_eq.trans List.length_range
  have hi : i.val < (xs.map (locals a.t)).length := by rw [List.length_map,len]; exact i.isLt
  rw [pack_get (fun x hx => (small x hx).trans (by decide)) hi]
  refine ⟨small _ (List.getElem_mem hi),?_⟩
  have get := congrArg (fun ys : List Nat => ys[i.val]?) eq
  have h₁ : i.val < (front v).length := by rw [front,List.length_ofFn]; exact i.isLt
  have h₂ : i.val < (xs.map a.code).length := by rw [List.length_map,len]; exact i.isLt
  rw [List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,Option.some.injEq] at get
  simp only [List.getElem_map,front,List.getElem_ofFn] at get
  rw [List.getElem_map]
  exact get.symm
structure Represents (a : Wing) (p : Fam) (s : Symbols) (x : Nat) (h : H) : Prop where
  uses : a.Uses p h
  ends : a.Ends s h
  columns : ∀ i : Fin 5, col x i.val = (p h (start i)).val
  symbols : ∀ i : Fin 5, a.lift (sym x i.val) = (s h (start i)).val
  limit : ∀ i : Fin 5, sym x i.val < 5
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem locate (f : Profile 5 p s) (levels : Histogram d s) (z : Proper a d.val)
    (uses : a.Uses p h) (ends : a.Ends s h) :
    ∃ x < a.g.n, Represents a p s (a.g.get x) h := by
  obtain ⟨σ,eq⟩ := row_perm f h
  have perm := prefix_hist levels ends
  rw [← z.labels] at perm
  obtain ⟨xs,e,r⟩ := lift_perm perm
  have info := compact a (s h) r e
  have inc : Increases (packFive (seq5 σ)) (packFive (xs.map (locals a.t))) := by
    intro i hi j hj ij lt
    let x : Fin 5 := ⟨i,hi⟩
    let y : Fin 5 := ⟨j,hj⟩
    rw [seq_get σ x,seq_get σ y,eq,eq] at lt
    have ord : p h (start x) < p h (start y) := lt
    have same : ((start x).val < 5 ↔ (start y).val < 5) := iff_of_true hi hj
    have up := f.increasing h h (start x) (start y) same
      (show start x ≤ start y from Nat.le_of_lt ij) ord.le (.inr ord.ne)
    have num : (s h (start x)).val < (s h (start y)).val := up
    rw [← (info x).2,← (info y).2] at num
    exact lt_of_not_ge (fun rev => (not_le_of_gt num) ((z.order (info y).1 (info x).1).mpr rev))
  obtain ⟨u,hu,w⟩ := (atlas z.kind).find (seq_perm σ) r inc
  have small : packFive (seq5 σ) < 32768 := by
    have bnd := pack_lt (L:=seq5 σ) (fun _ hx =>
      (List.mem_range.mp ((seq_perm σ).mem_iff.mp hx)).trans (by decide))
    have len : (seq5 σ).length = 5 := List.length_ofFn
    rw [len] at bnd
    exact bnd
  have l : a.g.get u % 32768 = packFive (seq5 σ) := by
    change (graph a.t).get u % 32768 = _
    rw [w]; omega
  have t : a.g.get u / 32768 = packFive (xs.map (locals a.t)) := by
    change (graph a.t).get u / 32768 = _
    rw [w]; omega
  refine ⟨u,hu,uses,ends,?_,?_,?_⟩
  · intro i; rw [col,l,seq_get,eq]
  · intro i; rw [sym,t]; exact (info i).2
  intro i; rw [sym,t]; exact (info i).1
end J.Cut.Projected.Batch2
namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local J.Cut.Graph
open J.Cut.Ordered.Two.Local.GraphTable
open Projection Function Finset
open scoped Classical
variable {p : Fam} {s : Symbols} {d : I} {a b : Wing} {h k : H}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem compatible_move {i j p q s t p' q' s' t' : Nat}
    (ok : compatible i p s j q t = true)
    (le : p ≤ q ↔ p' ≤ q') (ge : q ≤ p ↔ q' ≤ p')
    (u : s ≤ t ↔ s' ≤ t') (v : t ≤ s ↔ t' ≤ s') :
    compatible i p' s' j q' t' = true := by
  have e : p' = q' ↔ p = q := by omega
  have b : (s' == t') = (s == t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    omega
  have w : decide (s' < t') = decide (s < t) := decide_eq_decide.mpr (by omega)
  have z : decide (t' < s') = decide (t < s) := decide_eq_decide.mpr (by omega)
  simp only [compatible,e,← le,← ge,b,w,z]
  exact ok
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem compatible_old (f : Profile 5 p s) (h k : H) (i j : Fin 5) :
    compatible i.val (p h (start i)).val (s h (start i)).val
      j.val (p k (start j)).val (s k (start j)).val = true := by
  rw [compatible]
  split
  · rename_i e
    have same : i = j := Fin.ext e.1
    subst j
    exact beq_iff_eq.mpr (congrArg Fin.val (f.same h k _ (Fin.ext e.2)))
  rename_i ne
  split
  · rename_i g
    have different : start i ≠ start j ∨ p h (start i) ≠ p k (start j) := by
      by_contra! he
      exact ne ⟨congrArg Fin.val (start_inj he.1),congrArg Fin.val he.2⟩
    exact decide_eq_true (f.increasing h k (start i) (start j) (iff_of_true i.isLt j.isLt)
      g.1 g.2 different)
  split
  · rename_i g
    have different : start j ≠ start i ∨ p k (start j) ≠ p h (start i) := by
      by_contra! he
      exact ne ⟨congrArg Fin.val (start_inj he.1.symm),congrArg Fin.val he.2.symm⟩
    exact decide_eq_true (f.increasing k h (start j) (start i) (iff_of_true j.isLt i.isLt)
      g.1 g.2 different)
  rfl
variable {x y : Nat} {L R : List Nat}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Represents.local_edge (f : Profile 5 p s) (proper : Proper a d.val)
    (u : Represents a p s x h) (v : Represents a p s y k) :
    Related x y localMap := by
  have lk : ∀ i : Fin 5, J.Cut.Ordered.Two.Local.level localMap i.val = 2*i.val+1 := by decide
  intro i hi j hj
  let r : Fin 5 := ⟨i,hi⟩
  let w : Fin 5 := ⟨j,hj⟩
  have sm := (f.cut h (start r)).mpr hi
  have cmp : J.Cut.Ordered.Two.Local.level localMap (p h (start r)).val = 2 * (p h (start r)).val + 1 := lk ⟨_,sm⟩
  rw [u.columns r,v.columns w,cmp]
  apply compatible_move (compatible_old f h k r w)
  · omega
  · omega
  · rw [← u.symbols r,← v.symbols w]
    exact proper.order (u.limit r) (v.limit w)
  rw [← u.symbols r,← v.symbols w]
  exact proper.order (v.limit w) (u.limit r)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Represents.cross_edge (f : Profile 5 p s) (ok : respects a b = true)
    (u : Represents a p s x h) (v : Represents b p s y k) :
    Cross x y a.cross := by
  simp only [respects,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq,decide_eq_decide] at ok
  intro i hi j hj
  let r : Fin 5 := ⟨i,hi⟩
  let w : Fin 5 := ⟨j,hj⟩
  have edge := (ok _ (u.limit r)).2 _ (v.limit w)
  rw [u.columns r,v.columns w]
  apply compatible_move (compatible_old f h k r w) Iff.rfl Iff.rfl
  · rw [← u.symbols r,← v.symbols w]
    exact edge.1.symm
  rw [← u.symbols r,← v.symbols w]
  exact edge.2.symm
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Represents.unique (r : Regular p)
    (u : Represents a p s x h) (v : Represents a p s x k) : h = k := by
  apply r.distinct
  apply Equiv.ext
  intro i
  by_cases hi : i.val < 5
  · exact Fin.ext ((u.columns ⟨i.val,hi⟩).symm.trans (v.columns ⟨i.val,hi⟩))
  have last : ∀ i : I, ¬i.val < 5 → i = 5 ∨ i = 6 := by decide
  rcases last _ hi with rfl|rfl
  · exact u.uses.1.trans v.uses.1.symm
  exact u.uses.2.trans v.uses.2.symm
structure Grouped (a : Wing) (p : Fam) (s : Symbols) (L : List Nat) : Prop where
  clique : a.g.Clique L
  hit : ∀ i ∈ L, ∃ h, Represents a p s (a.g.get i) h
  total : ∀ h, a.Uses p h → ∃ i ∈ L, Represents a p s (a.g.get i) h
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Grouped.cross_edges (f : Profile 5 p s) (ok : respects a b = true)
    (u : Grouped a p s L) (v : Grouped b p s R) :
    ∀ i ∈ L, ∀ j ∈ R, Cross (a.g.get i) (b.g.get j) a.cross := by
  intro i hi j hj
  obtain ⟨h,w⟩ := u.hit i hi
  obtain ⟨k,z⟩ := v.hit j hj
  exact w.cross_edge f ok z
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem group (f : Profile 5 p s) (reg : Regular p) (levels : Histogram d s)
    (z : Proper a d.val) (ends : ∀ h, a.Uses p h → a.Ends s h) :
    ∃ L, Grouped a p s L ∧ L.length = (univ.filter (a.Uses p)).card := by
  let T := univ.filter (a.Uses p)
  have hit (h : H) (hh : h ∈ T) : ∃ i < a.g.n, Represents a p s (a.g.get i) h :=
    locate f levels z (mem_filter.mp hh).2 (ends h (mem_filter.mp hh).2)
  choose g bound repr using hit
  let w (h : H) := if hh : h ∈ T then g h hh else 0
  have info (h : H) (hh : h ∈ T) : w h < a.g.n ∧ Represents a p s (a.g.get (w h)) h := by
    rw [show w h = g h hh from dif_pos hh]
    exact ⟨bound h hh,repr h hh⟩
  have inj : Set.InjOn w (↑T) := by
    intro h hh k hk e
    have u := (info h hh).2
    rw [e] at u
    exact u.unique reg (info k hk).2
  let L := (T.image w).sort (· ≥ ·)
  have desc : L.Pairwise (· > ·) := (sortedGT_sort (T.image w)).pairwise
  have vertexInfo (i : Nat) (hi : i ∈ L) : i < a.g.n ∧ ∃ h, Represents a p s (a.g.get i) h := by
    obtain ⟨h,hh,rfl⟩ := mem_image.mp ((mem_sort _).mp hi)
    exact ⟨(info h hh).1,h,(info h hh).2⟩
  refine ⟨L,⟨⟨desc,fun i hi => (vertexInfo i hi).1,?_⟩,fun i hi => (vertexInfo i hi).2,?_⟩,?_⟩
  · intro i hi j hj
    obtain ⟨h,u⟩ := (vertexInfo i hi).2
    obtain ⟨k,v⟩ := (vertexInfo j hj).2
    exact u.local_edge f z v
  · intro h hh
    have tmem : h ∈ T := mem_filter.mpr ⟨mem_univ _,hh⟩
    exact ⟨w h,(mem_sort _).mpr (mem_image_of_mem w tmem),(info h tmem).2⟩
  exact (length_sort _).trans (card_image_of_injOn inj)
end J.Cut.Projected.Batch2
namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local J.Cut.Graph
open J.Cut.Ordered.Two.Local.GraphTable
open Projection Function Finset
open scoped Classical
variable {p : Fam} {s : Symbols} {d : I} {a b : Wing} {h k : H}
variable {x : Nat} {L R : List Nat} {z : Scene}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Reads (m : Nat) (p : Fam) (s : Symbols) :=
  ∀ (h : H) (i : I), (m >>> (6*(7*h.val+i.val))) % 64 =
    (p h i).val + 8 * (s h i).val
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Represents.cell (r : Represents a p s x h) (i : I) :
    a.cell x i.val = (p h i).val + 8*(s h i).val := by
  by_cases hi : i.val < 5
  · rw [Wing.cell,if_pos hi,r.columns ⟨i.val,hi⟩,r.symbols ⟨i.val,hi⟩]
    rfl
  have last : ∀ i : I, ¬i.val < 5 → i = 5 ∨ i = 6 := by decide
  rcases last _ hi with rfl|rfl
  · rw [r.uses.1,r.ends.1]
    cases e : a.outer <;> simp [Wing.cell,Wing.col5,e]
  rw [r.uses.2,r.ends.2]
  cases e : a.outer <;> simp [Wing.cell,Wing.col6,e]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem line_bound (a : Wing) (x : Nat) : a.line x < 2^42 := by
  have b : ∀ u ∈ ((List.range 7).map fun i => a.cell x i % 64), u < 2^6 := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact Nat.mod_lt _ (by decide)
  have q := digits_lt b
  rw [List.length_map,List.length_range] at q
  exact q
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Represents.line (r : Represents a p s x h) (i : I) :
    a.line x / 2^(6*i.val) % 64 = (p h i).val + 8*(s h i).val := by
  let t := (List.range 7).map fun j => a.cell x j % 64
  have bnd : ∀ u ∈ t, u < 2^6 := by
    intro u hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    exact Nat.mod_lt _ (by decide)
  have e := digits_get bnd (k:=i.val) (by simp [t])
  simp only [t,List.getElem_map,List.getElem_range,r.cell i] at e
  rwa [Nat.mod_eq_of_lt (show (p h i).val + 8*(s h i).val < 64 by omega)] at e
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Grouped.row (u : Grouped a p s L) (h : H) (ha : a.Uses p h) :
    ∃ w ∈ a.rows L, ∀ i : I, w / 2^(6*i.val) % 64 =
      (p h i).val + 8*(s h i).val := by
  obtain ⟨i,hi,r⟩ := u.total h ha
  exact ⟨a.line (a.g.get i),List.mem_map.mpr ⟨i,hi,rfl⟩,r.line⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem choose_order (r : Regular p) (m : Nat)
    (pick : ∀ h : H, ∃ j : H, ∀ i : I,
      (m >>> (6*(7*j.val+i.val))) % 64 = (p h i).val + 8 * (s h i).val) :
    ∃ g : Equiv.Perm H, Reads m (p ∘ g) (s ∘ g) := by
  choose f eq using pick
  have inj : Injective f := by
    intro h k e
    apply r.distinct
    apply Equiv.ext
    intro i
    have cmp := eq h i
    rw [e,eq] at cmp
    exact Fin.ext (by omega)
  let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨τ.symm,fun h i => ?_⟩
  have e : f (τ.symm h) = h := τ.apply_symm_apply _
  have u := eq (τ.symm h) i
  rw [e] at u
  exact u
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem encode (reg : Regular p) (u : Grouped z.a p s L) (v : Grouped z.b p s R)
    (both : ∀ h : H, z.a.Uses p h ∨ z.b.Uses p h) (size : L.length + R.length = 6) :
    ∃ g : Equiv.Perm H, Reads (msg z (L,R)) (p ∘ g) (s ∘ g) := by
  let rows := z.a.rows L ++ z.b.rows R
  have len : rows.length = 6 := by
    simpa only [rows,Wing.rows,List.length_append,List.length_map] using size
  have bound : ∀ y ∈ rows, y < 2^42 := by
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact line_bound _ _
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact line_bound _ _
  apply choose_order reg
  intro h
  rcases both h with l|r
  · obtain ⟨y,hy,eq⟩ := u.row h l
    obtain ⟨j,t⟩ := message_member rows len bound (List.mem_append.mpr (.inl hy))
    exact ⟨j,fun i => (t i).trans (eq i)⟩
  obtain ⟨y,hy,eq⟩ := v.row h r
  obtain ⟨j,t⟩ := message_member rows len bound (List.mem_append.mpr (.inr hy))
  exact ⟨j,fun i => (t i).trans (eq i)⟩
variable {D : List Scene} {M : Nat → Masks} {m n c : Nat}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Inventory.produce (iv : Inventory D) (ok : ∀ t, test (M t) (graph t) = true)
    (f : Profile 5 p s) (reg : Regular p) (counts : Classes p)
    (hd : ∀ d : I, (∀ h, ∃ q : Equiv.Perm I, ∀ i, s h i = J.Cut.Projected.level d (q i)) → d.val < 3) :
    ∃ z ∈ D, ∃ m ∈ rawList M z, ∃ g : Equiv.Perm H, Reads m (p ∘ g) (s ∘ g) := by
  obtain ⟨d,levels⟩ := f.levels
  obtain ⟨z,hz,u⟩ := iv.choose f counts (hd d levels) levels
  obtain ⟨L,l,e⟩ := group f reg levels u.a u.left
  obtain ⟨R,r,t⟩ := group f reg levels u.b u.right
  have sz : L.length + R.length = 6 := by rw [e,t]; exact u.total
  have mem := joins_mem ok u.ab u.ba l.clique r.clique sz
    (by rw [t]; exact u.lo) (by rw [t]; exact u.hi)
    (l.cross_edges f u.ab r) (r.cross_edges f u.ba l)
  exact ⟨z,hz,msg z (L,R),List.mem_map.mpr ⟨(L,R),mem,rfl⟩,encode (z:=z) reg l r u.both sz⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Reads.col_eq (rd : Reads m p s) (k : H) (i : I) :
    rectCol m k i = (p k i).val := by
  unfold rectCol
  rw [← Nat.mod_mod_of_dvd _ (show 8 ∣ 64 by decide),rd k i,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem reject_rectangle (reg : Regular p) (e : Equiv.Perm H)
    (rd : Reads m (p ∘ e) (s ∘ e)) (r : Rect) (hr : rect m r = true) : False := by
  rcases r with ⟨a,b,c,d⟩
  simp only [rect,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,beq_iff_eq,
    decide_eq_true_eq,rd.col_eq,Function.comp_apply,Fin.val_inj] at hr
  exact hr.1.2 (e.injective (reg.rectangle (e a) (e b) (e c) (e d) (e.injective.ne hr.1.1)
    (fun i => hr.2 i (List.mem_finRange _))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem whole_at (m : Nat) (h : H) (i : I) :
    (m >>> (6*(7*h.val+i.val))) % 64 = whole m h / 2^(6*i.val) % 64 := by
  change (m >>> (6*(7*h.val+i.val))) % 64 =
    (m >>> (42*h.val)) % 2^42 / 2^(6*i.val) % 64
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    show 6*(7*h.val+i.val) = 42*h.val+6*i.val by omega,pow_add,
    ← Nat.div_div_eq_div_mul]
  have div : 2^(6*i.val)*64 ∣ 2^42 := by
    rw [show 64 = 2^6 by decide,← pow_add]
    exact pow_dvd_pow _ (by omega)
  rw [← Nat.mod_mul_right_div_self (m / 2^(42*h.val)),
    ← Nat.mod_mul_right_div_self ((m / 2^(42*h.val)) % 2^42),Nat.mod_mod_of_dvd _ div]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem transfer (reg : Regular p) (e : Equiv.Perm H)
    (rd : Reads m (p ∘ e) (s ∘ e)) (valid : aligns m n c = true) :
    ∃ g : Equiv.Perm H, Reads n (p ∘ g) (s ∘ g) := by
  apply choose_order reg
  intro h
  obtain ⟨j,rfl⟩ := e.surjective h
  have col := beq_iff_eq.mp (List.all_eq_true.mp valid j (List.mem_finRange _))
  refine ⟨idx c j.val,fun i => ?_⟩
  rw [whole_at,← col,← whole_at]
  exact rd j i
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Clear (D : List Scene) (M : Nat → Masks) (pool : List Nat) :=
  ∀ z ∈ D, ∀ m ∈ rawList M z,
    (∃ r, rect m r = true) ∨ skipA m = true ∨ (∃ n ∈ pool, ∃ c, aligns m n c = true)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem aCount_eq_card {m : Nat} {e : Equiv.Perm H} (rd : Reads m (p ∘ e) (s ∘ e)) :
    aCount m = (univ.filter fun h : H => p h 5 = 5).card := by
  have bit (h : H) : (m >>> (6 * (7 * h.val + 5))) % 8 = (p (e h) 5).val := by
    have hrd := rd h 5
    simp only [show (5 : I).val = 5 from rfl] at hrd
    rw [← Nat.mod_mod_of_dvd _ (show 8 ∣ 64 by decide), hrd, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
    rfl
  have bstep (n : Nat) : (bif Nat.beq n 5 then 1 else 0) = if n = 5 then 1 else 0 := by
    by_cases h : n = 5
    · subst h; simp
    · simp [h, show n.beq 5 = false by cases hb : n.beq 5 <;> simp_all [Nat.beq_eq]]
  have sum_eq : aCount m = ∑ h : H, if p (e h) 5 = 5 then 1 else 0 := by
    unfold aCount
    simp only [bstep]
    rw [Fin.sum_univ_six]
    have h0 := bit 0; have h1 := bit 1; have h2 := bit 2
    have h3 := bit 3; have h4 := bit 4; have h5 := bit 5
    simp only [Fin.ext_iff, show (5 : I).val = 5 from rfl]
    change _ = (if (p (e 0) 5).val = 5 then 1 else 0) + (if (p (e 1) 5).val = 5 then 1 else 0) +
      (if (p (e 2) 5).val = 5 then 1 else 0) + (if (p (e 3) 5).val = 5 then 1 else 0) +
      (if (p (e 4) 5).val = 5 then 1 else 0) + (if (p (e 5) 5).val = 5 then 1 else 0)
    simp only [← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
    rfl
  rw [sum_eq, Equiv.sum_comp e (fun h : H => if p h 5 = 5 then 1 else 0), sum_boole]
  rfl
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem coverage_of_clear {pool : List Nat}
    (iv : Inventory D) (ok : ∀ t, test (M t) (graph t) = true) (all : Clear D M pool)
    (f : Profile 5 p s) (reg : Regular p) (counts : Classes p)
    (hd : ∀ d : I, (∀ h, ∃ q : Equiv.Perm I, ∀ i, s h i = J.Cut.Projected.level d (q i)) → d.val < 3)
    (hA : (univ.filter fun h : H => p h 5 = 5).card = 3) :
    ∃ g : Equiv.Perm H, ∃ m ∈ pool, Reads m (p ∘ g) (s ∘ g) := by
  obtain ⟨z,hz,m,hm,e,rd⟩ := iv.produce ok f reg counts hd
  rcases all z hz m hm with ⟨r,bad⟩|sk|⟨n,hn,c,align⟩
  · exact (reject_rectangle reg e rd r bad).elim
  · exfalso
    have hsk : aCount m ≠ 3 := of_decide_eq_true sk
    rw [aCount_eq_card rd] at hsk
    exact hsk hA
  obtain ⟨g,gn⟩ := transfer reg e rd align
  exact ⟨g,n,hn,gn⟩
end J.Cut.Projected.Batch2
namespace J.Cut.Projected.Batch2
open Projection Function Finset
open scoped Classical
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem clear_entries : Clear scenes masks candidates := by
  intro z hz m hm
  obtain ⟨gs,hg,cs,pass⟩ := all_covered.hit z hz
  rcases scan_hit (ms:=rawList masks z) (cs:=cs) (gs:=gs) pass hm with bad|sk|⟨n,hn,e⟩
  · exact .inl bad
  · exact .inr (.inl sk)
  exact .inr (.inr ⟨n,List.mem_flatten.mpr ⟨gs,hg,hn⟩,e⟩)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem coverage {p : Fam} {s : H → I → I}
    (f : Profile 5 p s) (r : Regular p) (c : Classes p)
    (hd : ∀ d : I, (∀ h, ∃ q : Equiv.Perm I, ∀ i, s h i = J.Cut.Projected.level d (q i)) → d.val < 3)
    (hA : (univ.filter fun h : H => p h 5 = 5).card = 3) :
    ∃ g : Equiv.Perm H, ∃ m ∈ candidates, ∀ h : H, ∀ i : I,
      (m >>> (6 * (7*h.val+i.val))) % 64 =
        (p (g h) i).val + 8 * (s (g h) i).val :=
  coverage_of_clear (D:=scenes) ⟨scene_keys,scene_valid⟩ all_tested clear_entries f r c hd hA
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Reject : Prop :=
  ∀ {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {t : I → I},
    Match P S X Y Z W c → tags t X Y → simple t →
    ∀ (r : Relabel) (g : Equiv.Perm H), ∀ a ∈ candidates,
      (∀ h : H, ∀ i : I,
        (a >>> (6 * (7*h.val+i.val))) % 64 =
          (rankedP r P (g h) i).val + 8 * (rankedS r S t (g h) i).val) → False
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem card_row5_eq_iff {P : Fam} {T : Finset I} {r : Relabel}
    (hT : T = univ \ Marked.two)
    (hrow : ∀ i : I, i ∈ T ↔ (r.row i).val < 5)
    (hcol : ∀ i : I, i ∈ T ↔ (r.col i).val < 5)
    (hlt2 : ∀ h i, (P h i).val < 2 ↔ i.val < 2) :
    ((univ.filter fun h : H => rankedP r P h 5 = 5).card = 3) ↔
    ((univ.filter fun h : H => P h 0 = 0).card = 3) := by
  let i0 : I := r.row.symm 5
  let j0 : I := r.col.symm 5
  have hmem2 {x : I} : x ∈ Marked.two ↔ x.val < 2 := by
    simp [Marked.two]
  have hi0 : i0.val < 2 := by
    by_contra h
    have hmem : i0 ∈ T := by rw [hT, mem_sdiff]; exact ⟨mem_univ _, mt hmem2.mp h⟩
    have := (hrow i0).mp hmem
    simp [i0] at this
  have hj0 : j0.val < 2 := by
    by_contra h
    have hmem : j0 ∈ T := by rw [hT, mem_sdiff]; exact ⟨mem_univ _, mt hmem2.mp h⟩
    have := (hcol j0).mp hmem
    simp [j0] at this
  have hbi : (univ.filter fun h : H => rankedP r P h 5 = 5).card =
      (univ.filter fun h : H => P h i0 = j0).card := by
    refine card_bij (fun h _ => r.lab.symm h) ?_ ?_ ?_
    · intro h hh
      have e := (mem_filter.mp hh).2
      simp only [rankedP, Equiv.trans_apply] at e
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa [j0, i0] using congrArg r.col.symm e
    · intro h1 _ h2 _ e; exact r.lab.symm.injective e
    · intro h hh
      refine ⟨r.lab h, mem_filter.mpr ⟨mem_univ _, ?_⟩, r.lab.symm_apply_apply h⟩
      simp only [rankedP, Equiv.trans_apply, r.lab.symm_apply_apply]
      change r.col (P h (r.row.symm 5)) = 5
      rw [show r.row.symm 5 = i0 from rfl, (mem_filter.mp hh).2]
      exact r.col.apply_symm_apply 5
  rw [hbi]
  have hi0_cases : i0 = 0 ∨ i0 = 1 := by
    rcases (show i0.val = 0 ∨ i0.val = 1 by omega) with e | e <;> [left; right] <;> exact Fin.ext e
  have hj0_cases : j0 = 0 ∨ j0 = 1 := by
    rcases (show j0.val = 0 ∨ j0.val = 1 by omega) with e | e <;> [left; right] <;> exact Fin.ext e
  have heq_iff (h : H) : P h 1 = 1 ↔ P h 0 = 0 := by
    have h0 : (P h 0).val < 2 := (hlt2 h 0).mpr (by decide)
    have h1 : (P h 1).val < 2 := (hlt2 h 1).mpr (by decide)
    have hne : (P h 0).val ≠ (P h 1).val := fun f => (P h).injective.ne (by decide) (Fin.ext f)
    constructor <;> intro e <;> apply Fin.ext <;> simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one] at e ⊢ <;> omega
  have hne_iff (h : H) : P h 0 = 1 ↔ ¬P h 0 = 0 := by
    have h0 : (P h 0).val < 2 := (hlt2 h 0).mpr (by decide)
    constructor
    · intro e f; rw [e] at f; exact (by decide : (1:I) ≠ 0) f
    · intro e; apply Fin.ext; simp only [Fin.ext_iff, Fin.val_zero] at e; simp only [Fin.val_one]; omega
  have hne1_iff (h : H) : P h 1 = 0 ↔ ¬P h 0 = 0 := by
    have h1 : (P h 1).val < 2 := (hlt2 h 1).mpr (by decide)
    have h0 : (P h 0).val < 2 := (hlt2 h 0).mpr (by decide)
    have hne : P h 0 ≠ P h 1 := (P h).injective.ne (by decide)
    constructor <;> intro e
    · intro f; exact hne (f.trans e.symm)
    · have h01 : (P h 0).val = 1 := congrArg Fin.val ((hne_iff h).mpr e)
      have hne' : (P h 0).val ≠ (P h 1).val := fun f => hne (Fin.ext f)
      exact Fin.ext (by simp only [Fin.val_zero]; omega)
  rcases hi0_cases with hi0e | hi0e <;> rcases hj0_cases with hj0e | hj0e <;> rw [hi0e, hj0e]
  · have hf : (univ.filter fun h : H => P h 0 = 1) = univ.filter (fun h : H => ¬P h 0 = 0) := by
      ext h; simp [hne_iff]
    have ht := card_filter_add_card_filter_not (s := (univ : Finset H)) (fun h : H => P h 0 = 0)
    rw [card_univ, Fintype.card_fin] at ht; rw [hf]; omega
  · have hf : (univ.filter fun h : H => P h 1 = 0) = univ.filter (fun h : H => ¬P h 0 = 0) := by
      ext h; simp [hne1_iff]
    have ht := card_filter_add_card_filter_not (s := (univ : Finset H)) (fun h : H => P h 0 = 0)
    rw [card_univ, Fintype.card_fin] at ht; rw [hf]; omega
  · have hf : (univ.filter fun h : H => P h 1 = 1) = univ.filter (fun h : H => P h 0 = 0) := by
      ext h; simp [heq_iff]
    rw [hf]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem impossible (stop : Reject) {P S : Fam} {X Y Z W : Seq} {c : H → ℚ}
    (m : Match P S X Y Z W c) (st : stable P Marked.two)
    (hlt2 : ∀ h i, (P h i).val < 2 ↔ i.val < 2)
    (hU : ∃ a b : I, a ≠ b ∧ X a + Y a = X b + Y b ∧ ((univ.image fun i => X i + Y i).filter (· < X a + Y a)).card < 3)
    (hA0 : (univ.filter fun h : H => P h 0 = 0).card = 3) :
    False := by
  have cut : stable P (univ \ Marked.two) := by
    intro h i
    simp only [mem_sdiff,mem_univ,true_and,st h i]
  have card : (univ \ Marked.two).card = 5 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    decide
  obtain ⟨tag,r,sh,t,ord,each⟩ := sorted_missing m cut
  rw [card] at each
  let u := {r with lab := Equiv.refl H}
  have f : Profile 5 (rankedP u P) (rankedS u S tag) := each (Equiv.refl _)
  have hrow : ∀ i : I, i ∈ univ \ Marked.two ↔ (u.row i).val < 5 := by
    intro i; simpa [card, u] using (ord.rows.first i).symm
  have hcol : ∀ i : I, i ∈ univ \ Marked.two ↔ (u.col i).val < 5 := by
    intro i; simpa [card, u] using (ord.cols.first i).symm
  have hAu : ((univ.filter fun h : H => rankedP u P h 5 = 5).card = 3) ↔
      ((univ.filter fun h : H => P h 0 = 0).card = 3) :=
    card_row5_eq_iff rfl hrow hcol hlt2
  have hAp : (univ.filter fun h : H => rankedP u P h 5 = 5).card = 3 := hAu.mpr hA0
  have hd : ∀ d : I, (∀ h, ∃ q : Equiv.Perm I, ∀ i, rankedS u S tag h i = J.Cut.Projected.level d (q i)) → d.val < 3 := by
    intro d hlv
    obtain ⟨a, b, hab, hUab, hrank⟩ := hU
    have hdup : ∀ d0 i j : I, i ≠ j → J.Cut.Projected.level d0 i = J.Cut.Projected.level d0 j → J.Cut.Projected.level d0 i = d0 := by decide
    have htid : ∀ i : I, tag (tag i) = tag i := by
      rcases sh with rfl | ⟨x, y, _, rfl⟩
      · intro _; rfl
      · exact idempotent x y
    have hs_eq : rankedS u S tag 0 (u.row ((S 0).symm a)) = rankedS u S tag 0 (u.row ((S 0).symm b)) := by
      simp only [rankedS, u, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      rw [(t a b).mpr hUab]
    obtain ⟨q, hq⟩ := hlv 0
    have hne : q (u.row ((S 0).symm a)) ≠ q (u.row ((S 0).symm b)) := by
      intro e; exact hab ((S 0).symm.injective (u.row.injective (q.injective e)))
    have hd_eq : u.sym (tag a) = d := by
      have := hdup d _ _ hne ((hq _).symm.trans (hs_eq.trans (hq _)))
      rw [← hq _] at this
      simpa [rankedS, u, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using this
    have hsz : (univ.image tag).card = 6 := by
      have hle : (univ.image tag).card ≤ 6 := by
        have hsub : univ.image tag ⊆ (univ.erase b).image tag := by
          intro z hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hz
          by_cases hib : i = b
          · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab, mem_univ a⟩, hib ▸ (t a b).mpr hUab⟩
          · exact mem_image.mpr ⟨i, mem_erase.mpr ⟨hib, mem_univ i⟩, rfl⟩
        exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]))
      have hge : 6 ≤ (univ.image tag).card := by
        have hsub : univ.image (fun i => X i + Y i) ⊆ (univ.image tag).image (fun i => X i + Y i) := by
          intro z hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hz
          exact mem_image.mpr ⟨tag i, mem_image_of_mem _ (mem_univ i), (t _ _).mp (htid i)⟩
        exact m.sz.trans ((card_le_card hsub).trans card_image_le)
      omega
    have hlt_img : (univ.filter fun k : I => k < u.sym (tag a)) =
        (univ.image fun i => u.sym (tag i)).filter (· < u.sym (tag a)) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, iff_and_self]
      intro hk
      have hlt6 : (u.sym (tag a)).val < 6 := by
        have hm : u.sym (tag a) ∈ univ.image (fun i => u.sym (tag i)) := mem_image_of_mem _ (mem_univ a)
        rw [ord.compressed, hsz] at hm
        exact (mem_filter.mp hm).2
      rw [ord.compressed, hsz]
      exact mem_filter.mpr ⟨mem_univ _, Nat.lt_trans hk hlt6⟩
    have hcard_lt : d.val = (univ.filter fun k : I => k < d).card := by
      rw [show (univ.filter fun k : I => k < d) = univ.filter fun k : I => k.val < d.val from rfl]
      have : (univ.filter fun k : I => k.val < d.val) = (Finset.range d.val).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hk => ⟨k.val, hk, Fin.ext rfl⟩, fun ⟨v, hv, he⟩ => he ▸ hv⟩
      rw [this, card_image_of_injective _ (fun x y e => Subtype.ext (congrArg Fin.val e)), card_attach, Finset.card_range]
    rw [hcard_lt, ← hd_eq, hlt_img]
    have hbij : ((univ.image fun i => u.sym (tag i)).filter (· < u.sym (tag a))).card =
        ((univ.image fun i => X i + Y i).filter (· < X a + Y a)).card := by
      refine card_bij (fun k _ => X (u.sym.symm k) + Y (u.sym.symm k)) ?_ ?_ ?_
      · intro k hk
        obtain ⟨hkm, hklt⟩ := mem_filter.mp hk
        obtain ⟨i, _, rfl⟩ := mem_image.mp hkm
        have heq : X (u.sym.symm (u.sym (tag i))) + Y (u.sym.symm (u.sym (tag i))) = X i + Y i := by
          rw [Equiv.symm_apply_apply]
          exact (t _ _).mp (htid i)
        rw [heq]
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i), (ord.tags_lt i a).mp hklt⟩
      · intro k1 hk1 k2 hk2 heq
        obtain ⟨i1, _, rfl⟩ := mem_image.mp (mem_filter.mp hk1).1
        obtain ⟨i2, _, rfl⟩ := mem_image.mp (mem_filter.mp hk2).1
        have h1 : tag (u.sym.symm (u.sym (tag i1))) = tag i1 := by
          rw [Equiv.symm_apply_apply]; exact htid i1
        have h2 : tag (u.sym.symm (u.sym (tag i2))) = tag i2 := by
          rw [Equiv.symm_apply_apply]; exact htid i2
        exact congrArg u.sym (h1.symm.trans (((t _ _).mpr heq).trans h2))
      · intro z hz
        obtain ⟨hzm, hzlt⟩ := mem_filter.mp hz
        obtain ⟨i, _, rfl⟩ := mem_image.mp hzm
        refine ⟨u.sym (tag i), mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i), (ord.tags_lt i a).mpr hzlt⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        exact (t _ _).mp (htid i)
    rw [hbij]; exact hrank
  obtain ⟨g,a,ha,fit⟩ := coverage f (regular m u) (two_counts m u f.cut) hd hAp
  exact stop m t sh u g a ha fit
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem first_case (stop : Reject) : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨P,S,X,Y,Z,W,c,law,law',xi,yi,zi,wi,di,sz,ci,cover,apart,_,_,hlt2,_,_,_,_,_,_,hA0,hU,_⟩
  have st : stable P Marked.two := by
    intro h i
    simpa only [Marked.two,mem_filter,mem_univ,true_and] using hlt2 h i
  have m : Match P S X Y Z W c := ⟨law,law',xi,yi,zi,wi,di,sz,ci,cover,apart⟩
  exact impossible stop m st hlt2 hU hA0
end J.Cut.Projected.Batch2
namespace J.Cut.Projected.Batch2
open Projection Finset Function
open scoped Classical
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def H2 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ),
    let u := fun h i => Z i + Y (P h i)
    let U := fun i => X i + Y i
    (∀ h i,X i + Y (P h i)=U (S h i))∧
    (∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧
    Injective X∧Injective Y∧Injective Z∧Injective W∧
    Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧
    (∀ h j,(∃ i,u h i=c j)↔j≠h)∧
    (∀ h g,h≠g→∀ i,
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i) →
      (∃ b,u g b=u h i) →
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧
    P 0=Equiv.refl _∧S 0=Equiv.refl _∧
    (∀ h i,(P h i).val < 2↔i.val < 2)∧
    (∀ i,P 1 i=i↔i.val < 4)∧
    (∀ i j:Fin 7,i < j→(i.val < 2↔j.val < 2) →
      (i.val < 4↔j.val < 4)→X i < X j)∧
    18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧
    (∀ t:Fin 6→ℚ,∑ h,t h=0 →
      (∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧
    let F := fun h g => univ.filter fun i => P h i=P g i
    let D := fun h g => univ.filter fun i => P h i≠P g i
    (∀ h g,h≠g →
      let C := ((univ.erase h).erase g).image c
      Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧
      (C \ (F h g).image (u h)).card=(D h g).card - 3)∧
    (¬∃ p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧
    let A := univ.filter fun h => P h 0=0
    2 ≤ A.card∧A.card ≤ 4∧
    ∃ r s t v:Fin 6,r ∉ A∧s ∉ A∧r≠s∧t ∈ A∧v ∈ A∧t≠v∧
      c r + c s=c t + c v∧
      (∀ h ∈ A,u h 0=c r∧u h 1=c s)∧
      (∀ h ∉ A,u h 0=c t∧u h 1=c v)
end J.Cut.Projected.Batch2
end
section
namespace J.Cut.Projected.Batch2
open DiffWalk.Cat DiffWalk.Pruned
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem accepted : Reject := by
  intro P S X Y Z W c t m names simple r g a ha code
  exact Cert.via_catalogue m names simple DiffWalk.Orbit.covered2 Fast.coversAll AllVerified r g a ha code
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem closed_first : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := first_case accepted
end J.Cut.Projected.Batch2
end

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := J.Cut.Projected.Batch2.closed_first
