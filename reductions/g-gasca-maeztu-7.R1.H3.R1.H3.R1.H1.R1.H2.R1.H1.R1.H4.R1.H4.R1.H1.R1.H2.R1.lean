import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
# A common part of two matchings in a disconnected grid

Original degree-seven problem by @thatoneguy006.

Project the finite elimination matrix into a rational chart, preserving
all the required distinctions. A proper component or its complement
has two or three rows. The six permutations cannot exhaust all the
permutations of a three-row component, since that would require nine
symbol slots. For a two-row component, three assignments coincide
there. A kernel check on a sorted five-by-five additive grid shows
that some pair also coincides on another row.

Normalise the resulting pair as assignments zero and one, with their
common rows first. Exactly three or four rows move. Among the moving
cells the two assignments have disjoint projected values in the
three-row case and exactly one matching pair in the four-row case.

The four cases below separate the component size and common row count.
For two rows the four projected targets form a parallelogram. For three
rows a second order check on a four-by-four grid gives at least three
small assignments. There are at most five, with all seven symbols
determined by the small grid in the equality case.

The finite checks use only order comparisons. Equal symbol values are
allowed in the four-row test. Both checks use kernel reduction.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1

namespace J
open Finset Function Module
open scoped Classical

theorem sweep {I : Type} [Fintype I] [DecidableEq I]
    (keys : List I) (full : ∀ i, i ∈ keys)
    (rows : List ((I → ℚ) → ℚ))
    (lin : ∀ f ∈ rows, ∃ F : (I → ℚ) →ₗ[ℚ] ℚ, ∀ u, f u = F u) :
    let unit := fun (i j : I) => if i = j then (1:ℚ) else 0
    let step := fun (Q : I → I → ℚ) (f : (I → ℚ) → ℚ) =>
      match keys.find? (fun j => decide (f (Q j) ≠ 0)) with
      | none => Q
      | some j => fun i => Q i - (f (Q i) / f (Q j)) • Q j
    let B := rows.foldl step unit
    (∀ i, ∀ f ∈ rows, f (B i) = 0) ∧
      ∀ x : I → ℚ, (∀ f ∈ rows, f x = 0) → x = ∑ i, x i • B i := by
  let one := fun (i j : I) => if i = j then (1:ℚ) else 0
  let pivot := fun (Q : I → I → ℚ) (f : (I → ℚ) → ℚ) =>
    match keys.find? (fun j => decide (f (Q j) ≠ 0)) with
    | none => Q
    | some j => fun i => Q i - (f (Q i) / f (Q j)) • Q j
  change (∀ i, ∀ f ∈ rows, f ((rows.foldl pivot one) i) = 0) ∧
      ∀ x : I → ℚ, (∀ f ∈ rows, f x = 0) → x = ∑ i, x i • (rows.foldl pivot one) i
  induction rows using List.reverseRecOn with
  | nil =>
      refine ⟨by simp, ?_⟩
      intro x _
      funext k
      simp [Finset.sum_apply,one,mul_ite]
  | append_singleton rows f ih =>
      have prev (g) (hg : g ∈ rows) : g ∈ rows ++ [f] := List.mem_append_left _ hg
      have last : f ∈ rows ++ [f] := by simp
      obtain ⟨F,hF⟩ := lin f last
      obtain ⟨sat,rep⟩ := ih (fun g hg => lin g (prev g hg))
      let Q := rows.foldl pivot one
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (∀ i, ∀ g ∈ rows ++ [f], g (pivot Q f i) = 0) ∧
        ∀ x : I → ℚ, (∀ g ∈ rows ++ [f], g x = 0) → x = ∑ i, x i • pivot Q f i
      dsimp only [pivot]
      cases h : keys.find? (fun j => decide (f (Q j) ≠ 0)) with
      | none =>
        refine ⟨?_,fun x hx => rep x (fun g hg => hx g (prev g hg))⟩
        intro i g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact sat i g hg
        · obtain rfl := List.mem_singleton.mp hg
          simpa using List.find?_eq_none.mp h i (full i)
      | some j =>
        dsimp only
        have ht := List.find?_some h
        have nz : f (Q j) ≠ 0 := of_decide_eq_true ht
        constructor
        · intro i g hg
          obtain ⟨G,hG⟩ := lin g hg
          rw [hG, map_sub, map_smul, ← hG, ← hG, smul_eq_mul]
          rcases List.mem_append.mp hg with hg | hg
          · rw [show g (Q i) = 0 from sat _ _ hg, show g (Q j) = 0 from sat _ _ hg,
                mul_zero, sub_zero]
          · obtain rfl := List.mem_singleton.mp hg
            rw [div_mul_cancel₀ _ nz, sub_self]
        · intro x hx
          have formula : x = ∑ i, x i • Q i := rep x (fun g hg => hx g (prev g hg))
          have vanish : ∑ i, x i * f (Q i) = 0 := by
            have t := congrArg F formula
            rw [← hF,hx _ last,map_sum] at t
            simp only [map_smul,smul_eq_mul] at t
            simp only [← hF] at t
            exact t.symm
          simp_rw [smul_sub,smul_smul,← mul_div_assoc]
          rw [sum_sub_distrib,← sum_smul,← sum_div,vanish,zero_div,zero_smul,sub_zero]
          exact formula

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

set_option maxHeartbeats 1500000 in
theorem support_lb (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (L : Fin 6 → Equiv.Perm (Fin 7)) (F : Fin 6 → Equiv.Perm (Fin 7))
    (a b : Fin 7 → ℚ) (form : ∀ h i, u h (F h i) = a i + b (L h i)) :
    18 ≤ (univ.image (fun p : Fin 6 × Fin 7 => (p.2,L p.1 p.2))).card := by
  let A := univ.image (fun p : Fin 6 × Fin 7 => (p.2,L p.1 p.2))
  let v := fun p : Fin 7 × Fin 7 => a p.1 + b p.2
  let Z := A.image v
  let C := univ.image c
  let I := fun h z => univ.filter fun i => u h i = z
  let D := fun z => A.filter fun p => v p = z
  have used (h i) : u h i ∈ Z := by
    let j := (F h).symm i
    refine mem_image.mpr ⟨(j,L h j),mem_image.mpr ⟨(h,j),mem_univ _,rfl⟩,?_⟩
    exact (form h j).symm.trans (congrArg (u h) ((F h).apply_symm_apply i))
  have bound (h z) : (I h z).card ≤ (D z).card := by
    let f := fun i => ((F h).symm i,L h ((F h).symm i))
    have inj : Injective f := fun i j e => (F h).symm.injective (congrArg Prod.fst e)
    rw [← card_image_of_injective (I h z) inj]
    apply card_le_card
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(h,(F h).symm i),mem_univ _,rfl⟩,
      (form h ((F h).symm i)).symm.trans
        ((congrArg (u h) ((F h).apply_symm_apply i)).trans (mem_filter.mp hi).2)⟩
  have localBound (z : ℚ) :
      ∑ h, (I h z).card ≤ (D z).card + (if z ∈ C then 4 else 0) := by
    obtain ⟨h,_,top⟩ := exists_max_image (univ : Finset (Fin 6))
      (fun h => (I h z).card) univ_nonempty
    rw [← add_sum_erase _ _ (mem_univ h)]
    apply Nat.add_le_add (bound h z)
    by_cases seen : z ∈ C
    · rw [if_pos seen]
      obtain ⟨j,_,rfl⟩ := mem_image.mp seen
      have miss : I j (c j) = ∅ := by
        apply eq_empty_of_forall_notMem
        exact fun i hi => (cover j j).mp ⟨i,(mem_filter.mp hi).2⟩ rfl
      have hj : h ≠ j := by
        obtain ⟨k,ne⟩ := exists_ne j
        obtain ⟨i,hi⟩ := (cover k j).mpr ne.symm
        intro e
        subst h
        have high := top k (mem_univ k)
        have positive : 0 < (I k (c j)).card :=
          card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
        rw [miss,card_empty] at high
        omega
      rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hj.symm,mem_univ j⟩),miss,card_empty,zero_add]
      have small (k) (hk : k ∈ ((univ : Finset (Fin 6)).erase h).erase j) :
          (I k (c j)).card ≤ 1 := by
        have kh := (mem_erase.mp (mem_erase.mp hk).2).1
        by_contra! big
        obtain ⟨i,hi,t,ht,it⟩ := one_lt_card.mp big
        obtain ⟨r,hr,s,hs,rs⟩ := one_lt_card.mp (big.trans_le (top k (mem_univ k)))
        have e := (mem_filter.mp hi).2
        have fr := (mem_filter.mp hr).2.trans e.symm
        exact apart k h kh i (Or.inr ⟨i,t,it,rfl,(mem_filter.mp ht).2.trans e.symm⟩)
          ⟨r,fr⟩ (Or.inr ⟨r,s,rs,fr,(mem_filter.mp hs).2.trans e.symm⟩)
      apply le_trans (sum_le_sum small)
      rw [sum_const,smul_eq_mul,mul_one,
        card_erase_of_mem (mem_erase.mpr ⟨hj.symm,mem_univ j⟩),
        card_erase_of_mem (mem_univ h),card_univ,Fintype.card_fin]
    · rw [if_neg seen]
      apply le_of_eq
      apply sum_eq_zero
      intro k hk
      by_contra neq
      have pos := Nat.pos_of_ne_zero neq
      obtain ⟨i,hi⟩ := card_pos.mp pos
      obtain ⟨r,hr⟩ := card_pos.mp (pos.trans_le (top k (mem_univ k)))
      have e := (mem_filter.mp hi).2
      have no : ∀ j, c j ≠ u k i := fun j eq => seen (mem_image.mpr ⟨j,mem_univ _,eq.trans e⟩)
      exact apart k h (mem_erase.mp hk).1 i (Or.inl no)
        ⟨r,(mem_filter.mp hr).2.trans e.symm⟩ (Or.inl no)
  have allI (h) : ∑ z ∈ Z, (I h z).card = 7 := by
    have h' := card_eq_sum_card_fiberwise (s := univ) (t := Z) (f := u h)
      (fun i _ => used h i)
    rw [card_univ,Fintype.card_fin] at h'
    exact h'.symm
  have allD : ∑ z ∈ Z, (D z).card = A.card :=
    (card_eq_sum_card_fiberwise (s := A) (t := Z) (f := v)
      (fun _ hp => mem_image_of_mem _ hp)).symm
  have total := sum_le_sum (s := Z) (fun z _ => localBound z)
  rw [sum_comm,sum_add_distrib,allD,← sum_filter,sum_const,smul_eq_mul] at total
  simp_rw [allI] at total
  have cap : (Z.filter fun z => z ∈ C).card ≤ 6 := by
    rw [filter_mem_eq_inter]
    exact (card_le_card inter_subset_right).trans ((card_image_le (s := univ) (f := c)).trans (by simp))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
  change 18 ≤ A.card
  omega

theorem all_support (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (P S : Fin 6 → Equiv.Perm (Fin 7))
    (aa : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (bb : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (u : Fin 6 → Fin 7 → ℚ)
    (hh : ∀ h i, u h i = Z i + Y (P h i))
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False) :
    let enough := fun L : Fin 6 → Equiv.Perm (Fin 7) =>
      18 ≤ (univ.image (fun p : Fin 6 × Fin 7 => (p.2,L p.1 p.2))).card
    enough P ∧ enough S ∧ enough (fun h => (P h).symm.trans (S h)) := by
  let idp := fun _ : Fin 6 => Equiv.refl (Fin 7)
  refine ⟨support_lb u c cover apart P idp Z Y hh,?_,?_⟩
  · apply support_lb u c cover apart S idp (fun i => Z i-X i) (fun i => X i+Y i)
    intro h i
    change u h i = _
    rw [hh]
    linarith only [aa h i]
  · let E := fun h => (P h).symm.trans (S h)
    apply support_lb u c cover apart E (fun h => (P h).symm) (fun i => Y i-W i)
      (fun i => Z i+W i)
    intro h i
    have e := bb h ((P h).symm i)
    simp only [hh, E,Equiv.trans_apply,Equiv.apply_symm_apply] at e ⊢
    linarith only [e]

/- In a three-element grid with fixed rows and prescribed symbols, two
different matchings on a common column set must use the same cyclic
translates. In particular, at most one column set admits two matchings. -/
set_option maxHeartbeats 900000 in
theorem triple_shape (x y z a b c u v w d : ℚ)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (uv : u ≠ v) (vw : v ≠ w) (wu : w ≠ u)
    (ua : u = a ∨ u = b ∨ u = c) (va : v = a ∨ v = b ∨ v = c)
    (wa : w = a ∨ w = b ∨ w = c)
    (ne : ¬(u=a ∧ v=b ∧ w=c))
    (p : x+u=x+a ∨ x+u=y+b ∨ x+u=z+c)
    (q : y+v=x+a ∨ y+v=y+b ∨ y+v=z+c)
    (r : z+w=x+a ∨ z+w=y+b ∨ z+w=z+c)
    (moment : (x+a)^2 + (y+b)^2 + (z+c)^2 = (x+u)^2 + (y+v)^2 + (z+w)^2)
    (shift : a+b+c = x+y+z+3*d) :
    ((a = y+d ∧ b = z+d ∧ c = x+d) ∧ (u = z+d ∧ v = x+d ∧ w = y+d)) ∨
    ((a = z+d ∧ b = x+d ∧ c = y+d) ∧ (u = y+d ∧ v = z+d ∧ w = x+d)) := by
  have perm : (u=a ∧ v=c ∧ w=b) ∨ (u=b ∧ v=a ∧ w=c) ∨
      (u=c ∧ v=b ∧ w=a) ∨ (u=b ∧ v=c ∧ w=a) ∨ (u=c ∧ v=a ∧ w=b) := by
    grind only
  rcases perm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨e,f,g⟩ | ⟨e,f,g⟩
  · exfalso
    apply mul_ne_zero (sub_ne_zero.mpr yz) (sub_ne_zero.mpr bc)
    linear_combination moment / 2
  · exfalso
    apply mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr ab)
    linear_combination moment / 2
  · exfalso
    apply mul_ne_zero (sub_ne_zero.mpr zx) (sub_ne_zero.mpr ca)
    linear_combination moment / 2
  · have s : x+u=z+c := p.resolve_left (by rw [e]; exact fun h => ab (add_left_cancel h).symm)
        |>.resolve_left (by rw [e]; exact fun h => xy (add_right_cancel h))
    have t : y+v=x+a := q.resolve_right (by
      rw [f]
      exact not_or.mpr ⟨fun h => bc (add_left_cancel h).symm,fun h => yz (add_right_cancel h)⟩)
    left
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith only [s,t,e,f,g,shift]
  · have s : x+u=y+b := (p.resolve_left (by rw [e]; exact fun h => ca (add_left_cancel h))).resolve_right
      (by rw [e]; exact fun h => zx (add_right_cancel h).symm)
    have t : z+w=x+a := r.resolve_right (by
      rw [g]
      exact not_or.mpr ⟨fun h => yz (add_right_cancel h).symm,fun h => bc (add_left_cancel h)⟩)
    right
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith only [s,t,e,f,g,shift]

theorem three_perm {α : Type} (x y z : α) (r s t : α)
    (rs : r ≠ s) (st : s ≠ t) (tr : t ≠ r)
    (ir : r = x ∨ r = y ∨ r = z) (is' : s = x ∨ s = y ∨ s = z)
    (it : t = x ∨ t = y ∨ t = z) :
    (r=x ∧ s=y ∧ t=z) ∨ (r=x ∧ s=z ∧ t=y) ∨ (r=y ∧ s=x ∧ t=z) ∨
    (r=y ∧ s=z ∧ t=x) ∨ (r=z ∧ s=x ∧ t=y) ∨ (r=z ∧ s=y ∧ t=x) := by
  grind only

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

/- A four-position complement determines the cyclic order of the remaining
three labels, up to the two possible orientations. -/
set_option maxHeartbeats 1400000 in
theorem same_complement_sum (P S : Fin 6 → Equiv.Perm (Fin 7))
    (X Y : Fin 7 → ℚ) (xi : Injective X) (yi : Injective Y) (inj : Injective P)
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (i j k : Fin 7) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (st : ∀ h, Y (P h i) + Y (P h j) + Y (P h k) = Y i + Y j + Y k)
    (g h : Fin 6) (gh : g ≠ h)
    (same : ∀ l, l ∉ ({i,j,k} : Finset (Fin 7)) → P g l = P h l) :
    let d := (Y i+Y j+Y k-(X i+X j+X k))/3
    let plus := fun f => Y (P f i) = X j+d ∧ Y (P f j) = X k+d ∧ Y (P f k) = X i+d
    let minus := fun f => Y (P f i) = X k+d ∧ Y (P f j) = X i+d ∧ Y (P f k) = X j+d
    (plus g ∧ minus h) ∨ (minus g ∧ plus h) := by
  intro d plus minus
  let T : Finset (Fin 7) := {i,j,k}
  have sum (F : ℚ → ℚ) :
      F (X i + Y (P g i)) + F (X j + Y (P g j)) + F (X k + Y (P g k)) =
      F (X i + Y (P h i)) + F (X j + Y (P h j)) + F (X k + Y (P h k)) := by
    let a := fun f l => F (X l + Y (P f l))
    have total (f) : ∑ l, a f l = ∑ l, F (X l + Y l) := by
      simp only [a,add]
      exact Equiv.sum_comp (S f) (fun l => F (X l + Y l))
    have rest : ∑ l ∈ univ \ T, a g l = ∑ l ∈ univ \ T, a h l := by
      apply sum_congr rfl
      intro l hl
      simp only [a,same l (mem_sdiff.mp hl).2]
    have e := (total g).trans (total h).symm
    rw [← sum_sdiff (subset_univ T),← sum_sdiff (f := a h) (subset_univ T),rest,
      add_right_inj] at e
    simpa only [T,sum_insert (show i ∉ ({j,k} : Finset (Fin 7)) by simp [ij,ki.symm]),
      sum_pair jk,a,add_assoc] using e
  have rel (l) (hl : l ∈ T) :
      Y (P h l)=Y (P g i) ∨ Y (P h l)=Y (P g j) ∨ Y (P h l)=Y (P g k) := by
    let m := (P g).symm (P h l)
    have e : P g m = P h l := (P g).apply_symm_apply _
    have hm : m ∈ T := by
      by_contra n
      have z := (P h).injective ((same m n).symm.trans e)
      exact n (z.symm ▸ hl)
    rw [← e]
    simp only [T,mem_insert,mem_singleton] at hm
    rcases hm with a|a|a <;> simp [a]
  have sr (l) (hl : l ∈ T) :
      X l + Y (P h l) = X i + Y (P g i) ∨
      X l + Y (P h l) = X j + Y (P g j) ∨
      X l + Y (P h l) = X k + Y (P g k) := by
    by_contra! miss
    have e := sum (fun z => if X l + Y (P h l) = z then 1 else 0)
    simp only [if_neg miss.1,if_neg miss.2.1,if_neg miss.2.2] at e
    simp only [T,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl <;> simp only [if_true] at e <;>
      split_ifs at e <;> norm_num at e
  have ne : ¬(Y (P h i) = Y (P g i) ∧ Y (P h j) = Y (P g j) ∧ Y (P h k) = Y (P g k)) := by
    rintro ⟨a,b,c⟩
    apply gh
    apply inj
    apply Equiv.ext
    intro l
    by_cases hl : l ∈ T
    · simp only [T,mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl|rfl
      · exact yi a.symm
      · exact yi b.symm
      · exact yi c.symm
    · exact same l hl
  have s := st g
  have shift : Y (P g i) + Y (P g j) + Y (P g k) = X i + X j + X k + 3*d := by
    dsimp only [d]
    linarith only [s]
  have moment := sum (fun x => x^2)
  have pg : Injective (fun x => Y (P g x)) := yi.comp (P g).injective
  have ph : Injective (fun x => Y (P h x)) := yi.comp (P h).injective
  exact triple_shape _ _ _ _ _ _ _ _ _ d (xi.ne ij) (xi.ne jk) (xi.ne ki)
    (pg.ne ij) (pg.ne jk) (pg.ne ki) (ph.ne ij) (ph.ne jk) (ph.ne ki)
    (rel i (by simp [T])) (rel j (by simp [T])) (rel k (by simp [T])) ne
    (sr i (by simp [T])) (sr j (by simp [T])) (sr k (by simp [T])) moment shift
set_option maxHeartbeats 1400000 in
theorem five_large_sum (P S : Fin 6 → Equiv.Perm (Fin 7))
    (X Y : Fin 7 → ℚ) (xi : Injective X) (yi : Injective Y) (inj : Injective P)
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (i j k : Fin 7) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (st : ∀ h, Y (P h i) + Y (P h j) + Y (P h k) = Y i + Y j + Y k)
    (ind : ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
      (∀ i j, (∑ h, if P h i = j then t h else 0) = 0) → ∀ h, t h = 0) :
    let T := ({i,j,k} : Finset (Fin 7))
    let big := fun h (a : ↥(univ \ T)) => P h a
    5 ≤ (univ.image big).card := by
  intro T big
  let d := (Y i+Y j+Y k-(X i+X j+X k))/3
  let plus := fun f => Y (P f i) = X j+d ∧ Y (P f j) = X k+d ∧ Y (P f k) = X i+d
  let minus := fun f => Y (P f i) = X k+d ∧ Y (P f j) = X i+d ∧ Y (P f k) = X j+d
  have outside {p q} (h : big p = big q) (l : Fin 7) (hl : l ∉ T) : P p l = P q l :=
    congrFun h ⟨l,mem_sdiff.mpr ⟨mem_univ _,hl⟩⟩
  have orient {p q} (ne : p ≠ q) (same : big p = big q) :
      (plus p ∧ minus q) ∨ (minus p ∧ plus q) :=
    same_complement_sum P S X Y xi yi inj add i j k ij jk ki st p q ne (outside same)
  have left {p q} (hp : plus p) (hq : plus q) (l : Fin 7) (hl : l ∈ T) : P p l = P q l := by
    apply yi
    simp only [T,mem_insert,mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact hp.1.trans hq.1.symm
    · exact hp.2.1.trans hq.2.1.symm
    · exact hp.2.2.trans hq.2.2.symm
  have right {p q} (hp : minus p) (hq : minus q) (l : Fin 7) (hl : l ∈ T) :
      P p l = P q l := by
    apply yi
    simp only [T,mem_insert,mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact hp.1.trans hq.1.symm
    · exact hp.2.1.trans hq.2.1.symm
    · exact hp.2.2.trans hq.2.2.symm
  have unique {a b c e} (ab : a ≠ b) (ha : plus a) (hb : minus b)
      (same : big a = big b) (hc : plus c) (he : minus e) (same' : big c = big e) :
      a = c := by
    apply no_rectangle P ind a b c e ab
    intro l
    by_cases mem : l ∈ T
    · exact Or.inr ⟨left ha hc l mem,right hb he l mem⟩
    · exact Or.inl ⟨outside same l mem,outside same' l mem⟩
  have finish (a b) (ab : a ≠ b) (ha : plus a) (hb : minus b) (same : big a = big b) :
      5 ≤ (univ.image big).card := by
    have ib : Set.InjOn big ↑(univ.erase a) := by
      intro c hc e he eq
      by_contra ce
      rcases orient ce eq with ⟨u,v⟩ | ⟨u,v⟩
      · exact (mem_erase.mp hc).1 (unique ab ha hb same u v eq).symm
      · exact (mem_erase.mp he).1 (unique ab ha hb same v u eq.symm).symm
    have le := card_le_card (image_mono (f := big) (erase_subset a univ))
    rwa [card_image_iff.mpr ib,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
  by_cases ok : Function.Injective big
  · rw [card_image_of_injective _ ok,card_univ,Fintype.card_fin]
    decide
  · unfold Function.Injective at ok
    push Not at ok
    obtain ⟨a,b,same,ab⟩ := ok
    rcases orient ab same with ⟨u,v⟩|⟨u,v⟩
    · exact finish a b ab u v same
    · exact finish b a ab.symm v u same.symm

theorem cut_total {T : Finset (Fin 7)} {p : Equiv.Perm (Fin 7)} (Y : Fin 7 → ℚ)
    (st : ∀ l, p l ∈ T ↔ l ∈ T) :
    (∑ l ∈ T, Y (p l)) = ∑ l ∈ T, Y l := by
  have im : T.image p = T := by
    ext l
    constructor
    · intro ht
      obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
      exact (st m).mpr hm
    · intro hl
      exact mem_image.mpr ⟨p.symm l,(st _).mp (by rwa [Equiv.apply_symm_apply]),
        p.apply_symm_apply l⟩
  have a := sum_image (f := Y) (show Set.InjOn p ↑T from p.injective.injOn)
  rw [im] at a
  exact a.symm

theorem stable_sum {T : Finset (Fin 7)} {p s : Equiv.Perm (Fin 7)}
    (X Y : Fin 7 → ℚ) (add : ∀ l, X l + Y (p l) = X (s l) + Y (s l))
    (st : (∀ l, p l ∈ T ↔ l ∈ T) ∨ (∀ l, s l ∈ T ↔ l ∈ T)) :
    (∑ l ∈ T, Y (p l)) = ∑ l ∈ T, Y l := by
  rcases st with st|st
  · exact cut_total Y st
  · have a := cut_total (fun l => X l + Y l) st
    simp only [←add,sum_add_distrib,add_right_inj] at a
    exact a

set_option maxHeartbeats 1400000 in
theorem five_large_both (P S : Fin 6 → Equiv.Perm (Fin 7))
    (X Y : Fin 7 → ℚ) (xi : Injective X) (yi : Injective Y) (inj : Injective P)
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (i j k : Fin 7) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (st : ∀ h, (∀ l, P h l ∈ ({i,j,k} : Finset (Fin 7)) ↔ l ∈ ({i,j,k} : Finset (Fin 7))) ∨
      (∀ l, S h l ∈ ({i,j,k} : Finset (Fin 7)) ↔ l ∈ ({i,j,k} : Finset (Fin 7))))
    (ind : ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
      (∀ i j, (∑ h, if P h i = j then t h else 0) = 0) → ∀ h, t h = 0) :
    let T := ({i,j,k} : Finset (Fin 7))
    let big := fun h (a : ↥(univ \ T)) => P h a
    5 ≤ (univ.image big).card := by
  apply five_large_sum P S X Y xi yi inj add i j k ij jk ki _ ind
  intro h
  simpa only [sum_insert (show i ∉ ({j,k} : Finset (Fin 7)) by simp [ij,ki.symm]),
      sum_pair jk,add_assoc] using stable_sum X Y (add h) (st h)

end J

namespace J
open Finset Function
open scoped Classical

theorem avoid {I : Type} (s : Finset (I → ℚ)) :
    ∃ f : (I → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ s, x ≠ 0 → f x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases hz : x = 0
    · refine ⟨f,?_⟩
      intro y hy ny
      exact hf y ((mem_insert.mp hy).resolve_left (fun e => ny (e.trans hz))) ny
    have a : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    obtain ⟨i,hi⟩ := a
    let b := (insert x s).image (fun z => -(f z) / z i)
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset b
    refine ⟨f + t • (LinearMap.proj i : (I → ℚ) →ₗ[ℚ] ℚ),?_⟩
    intro y hy ny eq
    change f y + t * y i = 0 at eq
    by_cases yi : y i = 0
    · rw [yi,mul_zero,add_zero] at eq
      exact hf y ((mem_insert.mp hy).resolve_left (fun e => hi (e ▸ yi))) ny eq
    · apply ht
      exact mem_image.mpr ⟨y,hy, (div_eq_iff yi).mpr (by linarith only [eq])⟩

theorem rational_projection {I : Type} (s : Finset (I → ℚ)) :
    ∃ f : (I → ℚ) →ₗ[ℚ] ℚ, Set.InjOn f ↑s := by
  obtain ⟨f,hf⟩ := avoid ((s ×ˢ s).image (fun z => z.1 - z.2))
  refine ⟨f,?_⟩
  intro x hx y hy hxy
  by_contra ne
  exact hf (x-y) (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
    (sub_ne_zero.mpr ne) (by rw [map_sub,hxy,sub_self])

theorem of_vector {I : Type} [Fintype I] (P S : Fin 6 → Equiv.Perm (Fin 7))
    (x y z w : Fin 7 → I → ℚ)
    (aa : ∀ h i, x i + y (P h i) = x (S h i) + y (S h i))
    (bb : ∀ h i, z i + w (P h i) = z (S h i) + w (S h i))
    (xi : Injective x) (yi : Injective y) (zi : Injective z) (wi : Injective w)
    (di : Injective (fun i => x i - z i))
    (sz : 6 ≤ (univ.image fun i => x i + y i).card)
    (d : Fin 6 → Fin 6 × Fin 7) :
    let g := fun e : Fin 6 × Fin 7 => z e.2 + y (P e.1 e.2)
    (∀ h j, (∃ i, g (h,i) = g (d j)) ↔ j ≠ h) →
    (∀ h k, h ≠ k → ∀ i l, g (h,i) = g (k,l) →
      (∃ j, g (h,i) = g (d j)) ∧
      ((∀ a, g (h,a) = g (h,i) → a = i) ∨
      (∀ a, g (k,a) = g (k,l) → a = l))) →
    ∃ (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ),
      (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
      (∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) ∧
      (Injective X) ∧
      (Injective Y) ∧
      (Injective Z) ∧
      (Injective W) ∧
      (Injective (fun i => X i - Z i)) ∧
      (6 ≤ (univ.image fun i => X i + Y i).card) ∧
      (Injective c) ∧
      (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
      (let u := fun h i => Z i + Y (P h i)
          ∀ h k, h ≠ k → ∀ i,
            ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
            (∃ b, u k b = u h i) →
            ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False) := by
  intro g cover sep
  let A := ({x,y,z,w,fun i => x i-z i,fun i => x i+y i} : Finset (Fin 7 → I → ℚ))
  let s := A.biUnion fun a => univ.image a
  obtain ⟨f,hf⟩ := rational_projection (s ∪ univ.image g)
  have mem (a) (ha : a ∈ A) i : a i ∈ (s ∪ univ.image g : Finset _) :=
    mem_union_left _ (mem_biUnion.mpr ⟨a,ha,mem_image_of_mem a (mem_univ i)⟩)
  have inj (a) (ha : a ∈ A) (ia : Injective a) : Injective (f ∘ a) :=
    fun i j e => ia (hf (mem a ha i) (mem a ha j) e)
  have ti : Injective (fun j => g (d j)) := by
    intro h j e
    by_contra ne
    obtain ⟨i,hi⟩ := (cover h j).mpr (Ne.symm ne)
    exact (cover h h).mp ⟨i,hi.trans e.symm⟩ rfl
  have gm (e) : g e ∈ (s ∪ univ.image g : Finset _) :=
    mem_union_right _ (mem_image_of_mem g (mem_univ e))
  let u := fun h i => f (z i) + f (y (P h i))
  let c := fun j => f (g (d j))
  have eq (h i) : u h i = f (g (h,i)) := (map_add f _ _).symm
  have refl (e e') : f (g e) = f (g e') ↔ g e = g e' :=
    ⟨fun h => hf (gm e) (gm e') h,congrArg f⟩
  refine ⟨f ∘ x,f ∘ y,f ∘ z,f ∘ w,c,?_,?_,inj x (by simp [A]) xi,inj y (by simp [A]) yi,
    inj z (by simp [A]) zi,inj w (by simp [A]) wi,?_,?_,?_,?_,?_⟩
  · intro h i
    simp only [comp_apply,← map_add,aa]
  · intro h i
    simp only [comp_apply,← map_add,bb]
  · simp only [comp_apply,← map_sub]
    exact inj _ (by simp [A]) di
  · let m := fun i => x i + y i
    have t : Set.InjOn f ↑(univ.image m) := by
      have sm : univ.image m ⊆ s ∪ univ.image g := by
        intro b hb
        obtain ⟨i,_,rfl⟩ := mem_image.mp hb
        exact mem m (by simp [A,m]) i
      exact hf.mono sm
    simp only [comp_apply,← map_add]
    change 6 ≤ (univ.image (f ∘ m)).card
    rw [← image_image,card_image_iff.mpr t]
    exact sz
  · exact fun i j h => ti ((refl _ _).mp h)
  · intro h j
    change (∃ i, u h i = c j) ↔ j ≠ h
    simp only [c,eq,refl,cover]
  · intro _ h k ne i bad seen bad'
    obtain ⟨l,hl⟩ := seen
    change u k l = u h i at hl
    have same := (refl _ _).mp ((eq h i).symm.trans (hl.symm.trans (eq k l)))
    obtain ⟨⟨j,hj⟩,one⟩ := sep h k ne i l same
    have cj : c j = u h i := (congrArg f hj.symm).trans (eq h i).symm
    rcases one with left | right
    · obtain ⟨a,b,ab,ha,hb⟩ := bad.resolve_left (fun no => no j cj)
      have unique (a) (ha : u h a = u h i) : a = i :=
        left a ((refl _ _).mp ((eq h a).symm.trans (ha.trans (eq h i))))
      exact ab ((unique _ ha).trans (unique _ hb).symm)
    · obtain ⟨a,b,ab,ha,hb⟩ := bad'.resolve_left (fun no => no j cj)
      have unique (a) (ha : u k a = u h i) : a = l :=
        right a ((refl _ _).mp ((eq k a).symm.trans (ha.trans (hl.symm.trans (eq k l)))))
      exact ab ((unique _ ha).trans (unique _ hb).symm)

theorem extractAux (P S : Fin 6 → Equiv.Perm (Fin 7))
    (M : (Fin 4 × Fin 7) → (Fin 4 × Fin 7) → ℚ)
    (aa : ∀ k h i, M k (0,i) + M k (1,P h i) = M k (0,S h i) + M k (1,S h i))
    (bb : ∀ k h i, M k (2,i) + M k (3,P h i) = M k (2,S h i) + M k (3,S h i)) :
  let I := Fin 4 × Fin 7
  let A := Fin 6 × Fin 7
  let g := fun (a : A) (k : I) => M k (2,a.2) + M k (1,P a.1 a.2)
  (∃ pos : Bool,
    let x := fun (n : Fin 4) (i : Fin 7) (k : I) => M k (n,i)
    let m := fun i k => x 0 i k+x 1 i k
    let o := fun (L N : Fin 7→I→ℚ) =>
      ∀ i j,i≠j→∀ p,
        (∀ q,(L i p-L j p)*(N i q-N j q)=(N i p-N j p)*(L i q-L j q))→
        if pos then 0≤(L i p-L j p)*(N i p-N j p) else (L i p-L j p)*(N i p-N j p)≤0
    Injective (x 0)∧Injective (x 1)∧Injective (x 2)∧Injective (x 3)∧
    Injective (fun i k => x 0 i k-x 2 i k)∧
    6≤(univ.image m).card∧o (x 0) (x 2)∧o (x 1) (x 3)) →
  (∃ d : Fin 6→A,
  (∀ h j,(∃ i,g (h,i)=g (d j))↔j≠h)∧
  (∀ h k,h≠k→∀ i l,g (h,i)=g (k,l)→
    (∃ j,g (h,i)=g (d j))∧
    ((∀ a,g (h,a)=g (h,i)→a=i)∨
      (∀ a,g (k,a)=g (k,l)→a=l)))) →
  ∃ (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ),
      (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
      (∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) ∧
      (Injective X) ∧
      (Injective Y) ∧
      (Injective Z) ∧
      (Injective W) ∧
      (Injective (fun i => X i - Z i)) ∧
      (6 ≤ (univ.image fun i => X i + Y i).card) ∧
      (Injective c) ∧
      (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
      (let u := fun h i => Z i + Y (P h i)
          ∀ h k, h ≠ k → ∀ i,
            ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
            (∃ b, u k b = u h i) →
            ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False) := by
  intro I A g
  rintro ⟨_,xi,yi,zi,wi,di,sz,_⟩ ⟨d,cover,sep⟩
  let x := fun (n : Fin 4) (i : Fin 7) (k : I) => M k (n,i)
  exact of_vector P S (x 0) (x 1) (x 2) (x 3)
    (fun h i => funext fun k => aa k h i)
    (fun h i => funext fun k => bb k h i)
    xi yi zi wi di sz d cover sep

set_option maxHeartbeats 300000 in
theorem extract (P S : Fin 6 → Equiv.Perm (Fin 7))
    (links : List ((Fin 6 × Fin 7) × (Fin 6 × Fin 7))) :
  let I := Fin 4×Fin 7
  let A := Fin 6×Fin 7
  let K := (List.ofFn fun i : Fin 4 => List.ofFn fun j : Fin 7 => (i,j)).flatten
  let C := (List.ofFn fun h : Fin 6 => List.ofFn fun i : Fin 7 => (h,i)).flatten
  let law := fun (j k : Fin 4) (a : A) (x : I→ℚ) =>
    x (j,a.2)+x (k,P a.1 a.2)-(x (j,S a.1 a.2)+x (k,S a.1 a.2))
  let v := fun (x : I→ℚ) (a : A) => x (2,a.2)+x (1,P a.1 a.2)
  let rows := C.map (law 0 1)++C.map (law 2 3)++
    links.map (fun e x => v x e.1-v x e.2)
  let unit := fun (i j : I) => if i=j then (1:ℚ) else 0
  let step := fun (Q : I→I→ℚ) (f : (I→ℚ)→ℚ) =>
    match K.find? (fun j => decide (f (Q j)≠0)) with
    | none => Q
    | some j => fun i => Q i-(f (Q i) / f (Q j)) • Q j
  let M := rows.foldl step unit
  let g := fun (a : A) (k : I) => v (M k) a
  (∃ pos : Bool,
    let x := fun (n : Fin 4) (i : Fin 7) (k : I) => M k (n,i)
    let m := fun i k => x 0 i k+x 1 i k
    let o := fun (L N : Fin 7→I→ℚ) =>
      ∀ i j,i≠j→∀ p,
        (∀ q,(L i p-L j p)*(N i q-N j q)=(N i p-N j p)*(L i q-L j q))→
        if pos then 0≤(L i p-L j p)*(N i p-N j p) else (L i p-L j p)*(N i p-N j p)≤0
    Injective (x 0)∧Injective (x 1)∧Injective (x 2)∧Injective (x 3)∧
    Injective (fun i k => x 0 i k-x 2 i k)∧
    6≤(univ.image m).card∧o (x 0) (x 2)∧o (x 1) (x 3)) →
  (∃ d : Fin 6→A,
  (∀ h j,(∃ i,g (h,i)=g (d j))↔j≠h)∧
  (∀ h k,h≠k→∀ i l,g (h,i)=g (k,l)→
    (∃ j,g (h,i)=g (d j))∧
    ((∀ a,g (h,a)=g (h,i)→a=i)∨
      (∀ a,g (k,a)=g (k,l)→a=l)))) →
  ∃ (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ),
      (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
      (∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) ∧
      (Injective X) ∧
      (Injective Y) ∧
      (Injective Z) ∧
      (Injective W) ∧
      (Injective (fun i => X i - Z i)) ∧
      (6 ≤ (univ.image fun i => X i + Y i).card) ∧
      (Injective c) ∧
      (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
      (let u := fun h i => Z i + Y (P h i)
          ∀ h k, h ≠ k → ∀ i,
            ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
            (∃ b, u k b = u h i) →
            ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False) := by
  intro I A keys cells law v rows unit step M sig
  have flat (i j k l : I) : ∃ F : (I → ℚ) →ₗ[ℚ] ℚ,
      ∀ y : I → ℚ, y i + y j - (y k + y l) = F y := by
    let p := fun t : I => (LinearMap.proj t : (I → ℚ) →ₗ[ℚ] ℚ)
    exact ⟨p i + p j - (p k + p l),fun _ => rfl⟩
  have lin (f) (hf : f ∈ rows) : ∃ F : (I → ℚ) →ₗ[ℚ] ℚ, ∀ y, f y = F y := by
    simp only [rows,List.mem_append,List.mem_map] at hf
    rcases hf with ((⟨a,_,rfl⟩ | ⟨a,_,rfl⟩) | ⟨e,_,rfl⟩)
    · exact flat (0,a.2) (1,P a.1 a.2) (0,S a.1 a.2) (1,S a.1 a.2)
    · exact flat (2,a.2) (3,P a.1 a.2) (2,S a.1 a.2) (3,S a.1 a.2)
    · exact flat (2,e.1.2) (1,P e.1.1 e.1.2) (2,e.2.2) (1,P e.2.1 e.2.2)
  have sat (x : I → ℚ) : (∀ f ∈ rows, f x = 0) ↔
      (∀ h i, x (0,i) + x (1,P h i) = x (0,S h i) + x (1,S h i)) ∧
      (∀ h i, x (2,i) + x (3,P h i) = x (2,S h i) + x (3,S h i)) ∧
      (∀ e ∈ links, v x e.1 = v x e.2) := by
    simp only [rows,List.forall_mem_append,List.forall_mem_map,law,sub_eq_zero]
    have allCells : ∀ a : A, a ∈ cells := by
      rintro ⟨i,j⟩
      exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
    constructor
    · rintro ⟨⟨p,q⟩,r⟩
      exact ⟨fun h i => p (h,i) (allCells _),fun h i => q (h,i) (allCells _),r⟩
    · rintro ⟨p,q,r⟩
      exact ⟨⟨fun a _ => p a.1 a.2,fun a _ => q a.1 a.2⟩,r⟩
  have full : ∀ i : I, i ∈ keys := by
    rintro ⟨i,j⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
  have good : ∀ k, ∀ f ∈ rows, f (M k) = 0 := (sweep keys full rows lin).1
  clear_value M
  exact extractAux P S M
    (fun k => ((sat (M k)).mp (good k)).1)
    (fun k => ((sat (M k)).mp (good k)).2.1)
end J

namespace J.PCut.Five
open Finset Function

set_option maxRecDepth 32768 in
set_option maxHeartbeats 36000000 in
theorem checked :
  let V := (Fin 5) → (Fin 5)
  let B := V × V
  let idx := List.finRange 5
  let perms : List V := idx.permutations'.map fun l i => l[i.val]?.getD 0
  let within (p : V) := idx.all fun i => decide (2 ≤ i.val+(p i).val ∧ i.val+(p i).val ≤ 6)
  let options : List V := perms.filter within
  let single (b : B) := idx.all fun i =>
    decide (2 ≤ (b.1 i).val+(b.2 i).val ∧ (b.1 i).val+(b.2 i).val ≤ 6) &&
    idx.all fun j => decide (i < j → b.1 i < b.1 j → b.2 j < b.2 i)

  let choices : List B := (options.product options).filter single

  let both (a b : B) := idx.all fun i =>
    decide (a.1 i ≠ b.1 i) && idx.all fun j =>
    decide ((i ≤ j → a.1 i ≤ b.1 j → b.2 j < a.2 i) ∧
            (j ≤ i → b.1 j ≤ a.1 i → a.2 i < b.2 j))

  let check := choices.all fun a =>
    let L := choices.filter (both a)
    L.all fun b => L.all fun d => !(both b d)
  check = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem share (x y z : (Fin 5) → ℚ) (xi : Injective x) (yi : Injective y)
    (P K : (Fin 3) → Equiv.Perm (Fin 5))
    (law : ∀ h i, x i + y (P h i) + z (K h i) = 0) :
    ∃ h g, h ≠ g ∧ ∃ i, P h i = P g i := by
  let V := (Fin 5) → (Fin 5)
  let B := V × V
  let idx := List.finRange 5
  let perms : List V := idx.permutations'.map fun l i => l[i.val]?.getD 0
  let band (i j : (Fin 5)) := 2 ≤ i.val+j.val ∧ i.val+j.val ≤ 6
  let within (p : V) := idx.all fun i => decide (2 ≤ i.val+(p i).val ∧ i.val+(p i).val ≤ 6)
  let options : List V := perms.filter within
  let single (b : B) := idx.all fun i =>
    decide (2 ≤ (b.1 i).val+(b.2 i).val ∧ (b.1 i).val+(b.2 i).val ≤ 6) &&
    idx.all fun j => decide (i < j → b.1 i < b.1 j → b.2 j < b.2 i)

  let choices : List B := (options.product options).filter single

  let both (a b : B) := idx.all fun i =>
    decide (a.1 i ≠ b.1 i) && idx.all fun j =>
    decide ((i ≤ j → a.1 i ≤ b.1 j → b.2 j < a.2 i) ∧
            (j ≤ i → b.1 j ≤ a.1 i → a.2 i < b.2 j))

  let check := choices.all fun a =>
    let L := choices.filter (both a)
    L.all fun b => L.all fun d => !(both b d)
  have mem_perm (σ : Equiv.Perm (Fin 5)) : (σ : V) ∈ perms := by
    refine List.mem_map.mpr ⟨idx.map σ, List.mem_permutations'.mpr σ.map_finRange_perm, ?_⟩
    funext i
    simp [idx,i.isLt]

  have good (p q : Equiv.Perm (Fin 5)) (hp : ∀ i, band i (p i))
      (hq : ∀ i, band i (q i)) (hx : ∀ i, band (p i) (q i))
      (h : ∀ i j, i < j → p i < p j → q j < q i) :
      ((p : V),(q : V)) ∈ choices := by
    have ok (r : Equiv.Perm (Fin 5)) (hr : ∀ i, band i (r i)) : (r : V) ∈ options :=
      List.mem_filter.mpr ⟨mem_perm r,List.all_eq_true.mpr (fun i _ => decide_eq_true (hr i))⟩
    refine List.mem_filter.mpr ⟨List.mem_product.mpr ⟨ok p hp,ok q hq⟩,?_⟩
    exact List.all_eq_true.mpr fun i _ => Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (hx i),List.all_eq_true.mpr fun j _ => decide_eq_true (h i j)⟩

  have cancel (a b d : B) (ha : a ∈ choices) (hb : b ∈ choices) (hd : d ∈ choices)
      (ab : both a b = true) (ad : both a d = true) (bd : both b d = true)
      (yes : check = true) : False := by
    have p := List.all_eq_true.mp yes a ha
    have r := List.all_eq_true.mp p b (List.mem_filter.mpr ⟨hb,ab⟩)
    have e := List.all_eq_true.mp r d (List.mem_filter.mpr ⟨hd,ad⟩)
    simp [bd] at e

  have done : check = true := checked

  let H := Fin 3

  have width3 (a b : H → (Fin 5))
      (anti : ∀ i j, i ≠ j → (a i < a j ∧ b j < b i) ∨ (a j < a i ∧ b i < b j)) :
      ∀ h, band (a h) (b h) := by
    have ab := anti 0 1 (by decide)
    have bc := anti 1 2 (by decide)
    have ca := anti 2 0 (by decide)
    intro h
    have aux (a b c x y z : (Fin 5))
        (u : (a < b ∧ y < x) ∨ (b < a ∧ x < y))
        (v : (b < c ∧ z < y) ∨ (c < b ∧ y < z))
        (w : (c < a ∧ x < z) ∨ (a < c ∧ z < x)) : band a x := by
      unfold band
      simp only [Fin.lt_def] at u v w
      rcases u with u|u <;> rcases v with v|v <;> rcases w with w|w <;> omega
    have hh : h = 0 ∨ h = 1 ∨ h = 2 := by fin_cases h <;> decide
    rcases hh with rfl|rfl|rfl
    · exact aux _ _ _ _ _ _ ab bc ca
    · exact aux _ _ _ _ _ _ bc ca ab
    · exact aux _ _ _ _ _ _ ca ab bc

  have width (x y : (Fin 5) → ℚ) (sx : StrictMono x) (sy : StrictMono y)
      (a b : H → (Fin 5)) (t : ℚ) (sum : ∀ h, x (a h) + y (b h) = t) (inj : Injective a) :
      ∀ h, band (a h) (b h) := by
    apply width3
    intro i j ne
    rcases lt_or_gt_of_ne (inj.ne ne) with e|e
    · exact Or.inl ⟨e,sy.lt_iff_lt.mp (by linarith only [sx e,sum i,sum j])⟩
    · exact Or.inr ⟨e,sy.lt_iff_lt.mp (by linarith only [sx e,sum i,sum j])⟩

  have distinct (x y z : (Fin 5) → ℚ) (yi : Injective y)
      (P K : H → Equiv.Perm (Fin 5))
      (law : ∀ h i, x i + y (P h i) + z (K h i) = 0)
      (sep : ∀ h g, h ≠ g → ∀ i, P h i ≠ P g i) :
      Injective z := by
    intro a b eq
    by_contra ne
    let u := fun k : Bool => if k then a else b
    have inj : Injective u := by
      intro i j e
      cases i <;> cases j
      · rfl
      · exact False.elim (ne e.symm)
      · exact False.elim (ne e)
      · rfl
    let f := fun p : H × Bool => (K p.1).symm (u p.2)
    have all (p) : x (f p) + y (P p.1 (f p)) + z b = 0 := by
      have l := law p.1 (f p)
      have e : K p.1 (f p) = u p.2 := (K _).apply_symm_apply _
      have v : z (u p.2) = z b := by unfold u; split <;> simp [eq]
      rwa [e,v] at l
    have ff : Injective f := by
      intro p q same
      have v := all p
      rw [same] at v
      have e : P p.1 (f q) = P q.1 (f q) := yi (by linarith only [all q,v])
      have a' : p.1 = q.1 := by
        by_contra bad
        exact sep p.1 q.1 bad (f q) e
      refine Prod.ext a' (inj ?_)
      change (K p.1).symm (u p.2) = (K q.1).symm (u q.2) at same
      rw [a'] at same
      exact (K _).symm.injective same
    have bad := Fintype.card_le_of_injective f ff
    norm_num [H] at bad

  have test (x y z : (Fin 5) → ℚ) (sx : StrictMono x) (sy : StrictMono y) (sz : StrictMono z)
      (P K : H → Equiv.Perm (Fin 5))
      (law : ∀ h i, x i + y (P h i) + z (K h i) = 0)
      (sep : ∀ h g, h ≠ g → ∀ i, P h i ≠ P g i) : False := by
    have sk (h g) (ne : h ≠ g) (i) : K h i ≠ K g i := by
      intro e
      have l := law h i
      rw [e] at l
      exact sep h g ne i (sy.injective (by linarith only [l,law g i]))
    have p (h g) (ne : h ≠ g) (j) : (P h).symm j ≠ (P g).symm j := by
      intro e
      apply sep h g ne ((P h).symm j)
      rw [Equiv.apply_symm_apply,e,Equiv.apply_symm_apply]
    have k (h g) (ne : h ≠ g) (j) : (K h).symm j ≠ (K g).symm j := by
      intro e
      apply sk h g ne ((K h).symm j)
      rw [Equiv.apply_symm_apply,e,Equiv.apply_symm_apply]
    have lt (h g : H) (i j : (Fin 5)) (a : i ≤ j) (b : P h i ≤ P g j)
        (n : i ≠ j ∨ P h i ≠ P g j) : K g j < K h i := by
      apply sz.lt_iff_lt.mp
      rcases n with n|n
      · linarith only [sx (lt_of_le_of_ne a n),sy.monotone b,law h i,law g j]
      · linarith only [sy (lt_of_le_of_ne b n),sx.monotone a,law h i,law g j]

    have xy (j : (Fin 5)) (h : H) : band ((K h).symm j) (P h ((K h).symm j)) := by
      refine width x y sx sy (fun t => (K t).symm j) (fun t => P t ((K t).symm j))
        (-z j) ?_ (fun u v e => Classical.byContradiction fun n => k u v n j e) h
      intro t
      exact eq_neg_of_add_eq_zero_left (by simpa using law t ((K t).symm j))
    have xz (j : (Fin 5)) (h : H) : band ((P h).symm j) (K h ((P h).symm j)) := by
      refine width x z sx sz (fun t => (P t).symm j) (fun t => K t ((P t).symm j))
        (-y j) ?_ (fun u v e => Classical.byContradiction fun n => p u v n j e) h
      intro t
      have l := law t ((P t).symm j)
      rw [Equiv.apply_symm_apply] at l
      linarith only [l]
    have yz (i : (Fin 5)) (h : H) : band (P h i) (K h i) :=
      width y z sy sz (fun t => P t i) (fun t => K t i) (-x i)
        (fun t => by linarith only [law t i]) (fun u v e => Classical.byContradiction fun n => sep u v n i e) h
    let r := fun h => ((P h : V),(K h : V))
    have g (h : H) : r h ∈ choices := by
      refine good (P h) (K h) ?_ ?_ ?_ ?_
      · intro i
        simpa only [Equiv.symm_apply_apply] using xy (K h i) h
      · intro i
        simpa only [Equiv.symm_apply_apply] using xz (P h i) h
      · exact fun i => yz i h
      · exact fun i j hi hj => lt h h i j hi.le hj.le (Or.inl hi.ne)
    have ok (h l : H) (ne : h ≠ l) : both (r h) (r l) = true := by
      apply List.all_eq_true.mpr
      intro i _
      refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (sep h l ne i),List.all_eq_true.mpr ?_⟩
      intro j _
      apply decide_eq_true
      constructor
      · exact fun a b => lt h l i j a b (or_iff_not_imp_left.mpr fun t =>
          by have e := not_not.mp t; subst j; exact sep h l ne i)
      · exact fun a b => lt l h j i a b (or_iff_not_imp_left.mpr fun t =>
          by have e := not_not.mp t; subst i; exact sep l h ne.symm j)
    exact cancel _ _ _ (g 0) (g 1) (g 2) (ok _ _ (by decide))
      (ok _ _ (by decide)) (ok _ _ (by decide)) done
  by_contra! sep
  have zi := distinct x y z yi P K law sep
  let a := Tuple.sort x
  let b := Tuple.sort y
  let d := Tuple.sort z
  have sa := (Tuple.monotone_sort x).strictMono_of_injective (xi.comp a.injective)
  have sb := (Tuple.monotone_sort y).strictMono_of_injective (yi.comp b.injective)
  have sd := (Tuple.monotone_sort z).strictMono_of_injective (zi.comp d.injective)
  apply test _ _ _ sa sb sd (fun h => (a.trans (P h)).trans b.symm)
    (fun h => (a.trans (K h)).trans d.symm)
  · intro h i
    simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply,a,b,d]
      using law h (a i)
  · exact fun h g ne i e => sep h g ne _ (b.symm.injective e)
end J.PCut.Five

namespace J.PCut.Deck
open Finset Function

set_option maxRecDepth 32768 in
set_option maxHeartbeats 36000000 in
theorem checked :
  let H := Fin 3
  let V := (Fin 4) → (Fin 4)
  let B := V × V
  let Table := H → B
  let idx := List.finRange 4
  let seq := List.finRange 3
  let perms : List V := idx.permutations'.map fun l i => l[i.val]?.getD 0
  let before (a b : B) (i j : (Fin 4)) : Prop := i ≤ j ∧ a.1 i ≤ b.1 j ∧ (i ≠ j ∨ a.1 i ≠ b.1 j)
  let single (a : B) := idx.all fun i => idx.all fun j =>
    decide (i < j → a.1 i < a.1 j → a.2 i < a.2 j)
  let choices : List B := (perms.product perms).filter single
  let key (a : B) := (((a.1 0).val * 4 + (a.1 1).val)*4 + (a.1 2).val)*4+(a.1 3).val
  let both (a b : B) :=
    decide (key a ≤ key b) &&
    (idx.all fun i =>
    idx.all fun j =>
      decide ((a.1 i = b.1 i → a.1 j = b.1 j → i = j) ∧
      (before a b i j → a.2 i < b.2 j) ∧
      (before b a j i → b.2 j < a.2 i)))

  let three (a b c : B) : Table := ![a,b,c]
  let tables : List Table := choices.flatMap fun a =>
    let L := choices.filter (both a)
    L.flatMap fun b => (L.filter (both b)).map (three a b)

  let blocks (a b : Table) : Bool :=
    seq.any fun h => seq.any fun k => idx.any fun i =>
      decide ((a h).1 i = (b k).1 i) &&
        (seq.any fun s => idx.any fun j =>
         decide ((a h).2 i ≤ (a s).2 j) &&
         (seq.any fun t => idx.any fun l =>
           decide ((b t).2 l ≤ (b k).2 i ∧ before (a s) (b t) j l)))
  let same (a b : Table) : Bool :=
    seq.all fun h => idx.all fun i => decide ((a h).1 i = (b h).1 i)
  let check : Bool := tables.all fun a => tables.all fun b => same a b || blocks a b || blocks b a
  check = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem unique (x y z w : (Fin 4) → ℚ) (xi : Injective x) (yi : Injective y)
    (P Q A B' : (Fin 3) → Equiv.Perm (Fin 4))
    (law : ∀ h i, x i + y (P h i) = z (Q h i))
    (law' : ∀ h i, x i + y (A h i) = w (B' h i))
    (sep : ∀ h k, h ≠ k → ∀ i j, P h i = P k i → P h j = P k j → i = j)
    (sep' : ∀ h k, h ≠ k → ∀ i j, A h i = A k i → A h j = A k j → i = j) :
    ∀ h, ∃ k, ∀ i, P h i = A k i := by
  let H := Fin 3
  let V := (Fin 4) → (Fin 4)
  let B := V × V
  let Table := H → B
  let idx := List.finRange 4
  let seq := List.finRange 3
  let perms : List V := idx.permutations'.map fun l i => l[i.val]?.getD 0
  let before (a b : B) (i j : (Fin 4)) : Prop := i ≤ j ∧ a.1 i ≤ b.1 j ∧ (i ≠ j ∨ a.1 i ≠ b.1 j)
  let single (a : B) := idx.all fun i => idx.all fun j =>
    decide (i < j → a.1 i < a.1 j → a.2 i < a.2 j)
  let choices : List B := (perms.product perms).filter single
  let key (a : B) := (((a.1 0).val * 4 + (a.1 1).val)*4 + (a.1 2).val)*4+(a.1 3).val
  let both (a b : B) :=
    decide (key a ≤ key b) &&
    (idx.all fun i =>
    idx.all fun j =>
      decide ((a.1 i = b.1 i → a.1 j = b.1 j → i = j) ∧
      (before a b i j → a.2 i < b.2 j) ∧
      (before b a j i → b.2 j < a.2 i)))

  let three (a b c : B) : Table := ![a,b,c]
  let tables : List Table := choices.flatMap fun a =>
    let L := choices.filter (both a)
    L.flatMap fun b => (L.filter (both b)).map (three a b)

  let blocks (a b : Table) : Bool :=
    seq.any fun h => seq.any fun k => idx.any fun i =>
      decide ((a h).1 i = (b k).1 i) &&
        (seq.any fun s => idx.any fun j =>
         decide ((a h).2 i ≤ (a s).2 j) &&
         (seq.any fun t => idx.any fun l =>
           decide ((b t).2 l ≤ (b k).2 i ∧ before (a s) (b t) j l)))
  let same (a b : Table) : Bool :=
    seq.all fun h => idx.all fun i => decide ((a h).1 i = (b h).1 i)
  let check : Bool := tables.all fun a => tables.all fun b => same a b || blocks a b || blocks b a
  have mem_perm (σ : Equiv.Perm (Fin 4)) : (σ : V) ∈ perms := by
    refine List.mem_map.mpr ⟨idx.map σ, List.mem_permutations'.mpr σ.map_finRange_perm, ?_⟩
    funext i
    simp [idx,i.isLt]

  have good (p q : Equiv.Perm (Fin 4))
      (h : ∀ i j, i < j → p i < p j → q i < q j) :
      ((p : V),(q : V)) ∈ choices := by
    refine List.mem_filter.mpr ⟨List.mem_product.mpr ⟨mem_perm p,mem_perm q⟩,?_⟩
    exact List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => decide_eq_true (h i j)

  have join (a : Table) (h : ∀ i, a i ∈ choices)
      (ok : ∀ i j, i < j → both (a i) (a j) = true) : a ∈ tables := by
    refine List.mem_flatMap.mpr ⟨a 0,h _,List.mem_flatMap.mpr
      ⟨a 1,List.mem_filter.mpr ⟨h _,ok _ _ (by decide)⟩,List.mem_map.mpr
      ⟨a 2,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨h _,ok _ _ (by decide)⟩,
        ok _ _ (by decide)⟩,?_⟩⟩⟩
    funext i
    fin_cases i <;> rfl

  let Pattern (x y z : Fin 4 → ℚ) (a : Table) :=
    StrictMono x ∧ StrictMono y ∧ Monotone z ∧ ∀ h i, x i + y ((a h).1 i) = z ((a h).2 i)

  have less {x y z w : Fin 4 → ℚ} {a b : Table} (p : Pattern x y z a) (q : Pattern x y w b) (h k : H) (i j : (Fin 4))
      (lt : before (a h) (b k) i j) : z ((a h).2 i) < w ((b k).2 j) := by
    rw [← p.2.2.2,← q.2.2.2]
    obtain ⟨ij,pq,d|d⟩ := lt
    · exact add_lt_add_of_lt_of_le (p.1 (lt_of_le_of_ne ij d)) (p.2.1.monotone pq)
    · exact add_lt_add_of_le_of_lt (p.1.monotone ij) (p.2.1 (lt_of_le_of_ne pq d))

  have clash {x y z w : Fin 4 → ℚ} {a b : Table} (p : Pattern x y z a) (q : Pattern x y w b) (bad : blocks a b = true) : False := by
    simp only [blocks,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at bad
    obtain ⟨h,_,k,_,i,_,tie,s,_,j,_,left,t,_,l,_,right,lt⟩ := bad
    have eq : z ((a h).2 i) = w ((b k).2 i) := by rw [← p.2.2.2,← q.2.2.2,tie]
    exact (less p q s t j l lt).not_ge ((q.2.2.1 right).trans (eq.ge.trans (p.2.2.1 left)))

  have done : check = true := checked

  have agree {x y z w : Fin 4 → ℚ} {a b : Table} (p : Pattern x y z a) (q : Pattern x y w b)
      (ha : a ∈ tables) (hb : b ∈ tables) (h : H) (i : (Fin 4)) : (a h).1 i = (b h).1 i := by
    have any := List.all_eq_true.mp (List.all_eq_true.mp done a ha) b hb
    rw [Bool.or_eq_true,Bool.or_eq_true] at any
    rcases any with (yes|bad)|bad
    · exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp yes h
        (by simp [seq])) i (by simp [idx]))
    · exact (clash p q bad).elim
    · exact (clash q p bad).elim

  have sort_table (x y z : (Fin 4) → ℚ) (sx : StrictMono x) (sy : StrictMono y)
      (P Q : H → Equiv.Perm (Fin 4)) (law : ∀ h i, x i + y (P h i) = z (Q h i))
      (sep : ∀ h k, h ≠ k → ∀ i j, P h i = P k i → P h j = P k j → i = j) :
      ∃ a ∈ tables, ∃ w, Pattern x y w a ∧ ∃ f : Equiv.Perm H,
        ∀ h i, (a h).1 i = P (f h) i := by
    let t := Tuple.sort z
    let w := z ∘ t
    let B := fun h => (Q h).trans t.symm
    let d : Table := fun h => ((P h : V),(B h : V))
    let f := Tuple.sort (key ∘ d)
    let a := d ∘ f
    have p : Pattern x y w a := by
      refine ⟨sx,sy,Tuple.monotone_sort z,?_⟩
      intro h i
      change x i + y (P (f h) i) = z (t (t.symm (Q (f h) i)))
      rw [law,t.apply_symm_apply]
    have lt (h k : H) (i j) (e : before (a h) (a k) i j) :
        (a h).2 i < (a k).2 j := lt_of_not_ge (fun ge => (less p p h k i j e).not_ge (p.2.2.1 ge))
    refine ⟨a,join a ?_ ?_,w,p,f,fun _ _ => rfl⟩
    · intro h
      exact good (P (f h)) (B (f h)) (fun i j ij pq =>
        lt h h i j ⟨ij.le,pq.le,Or.inl ij.ne⟩)
    intro h k hk
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (show key (a h) ≤ key (a k) from
      Tuple.monotone_sort (key ∘ d) hk.le),List.all_eq_true.mpr fun i _ =>
        List.all_eq_true.mpr fun j _ => decide_eq_true
          ⟨sep _ _ (f.injective.ne hk.ne) i j,lt h k i j,lt k h j i⟩⟩
  let a := Tuple.sort x
  let b := Tuple.sort y
  have sx := (Tuple.monotone_sort x).strictMono_of_injective (xi.comp a.injective)
  have sy := (Tuple.monotone_sort y).strictMono_of_injective (yi.comp b.injective)
  let r := fun (L : H → Equiv.Perm (Fin 4)) h => (a.trans (L h)).trans b.symm
  let s := fun (L : H → Equiv.Perm (Fin 4)) h => a.trans (L h)
  have lift (L K : H → Equiv.Perm (Fin 4)) (u : (Fin 4) → ℚ)
      (l : ∀ h i, x i + y (L h i) = u (K h i))
      (e : ∀ h k, h ≠ k → ∀ i j, L h i = L k i → L h j = L k j → i = j) :
      ∃ t ∈ tables, ∃ w, Pattern (x ∘ a) (y ∘ b) w t ∧
        ∃ f : Equiv.Perm H, ∀ h i, (t h).1 i = r L (f h) i := by
    apply sort_table (x ∘ a) (y ∘ b) u sx sy (r L) (s K)
    · intro h i
      simp only [r,s,comp_apply,Equiv.trans_apply,b.apply_symm_apply,l]
    intro h k ne i j i₁ j₁
    exact a.injective (e _ _ ne _ _ (b.symm.injective i₁) (b.symm.injective j₁))
  obtain ⟨t,ht,_,pt,f,ft⟩ := lift P Q z law sep
  obtain ⟨u,hu,_,pu,g,gu⟩ := lift A B' w law' sep'
  intro h
  obtain ⟨l,rfl⟩ := f.surjective h
  refine ⟨g l,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := a.surjective i
  exact b.symm.injective ((ft l j).symm.trans ((agree pt pu ht hu l j).trans (gu l j)))
end J.PCut.Deck

open Finset Function
open scoped Classical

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

def H3 : Prop :=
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
    (∀ h i,(P h i).val < 3↔i.val < 3)∧
    (∀ i,P 1 i=i↔i.val < 3)∧
    (∀ i j:Fin 7,i < j→(i.val < 3↔j.val < 3) →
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
    let T := ({0,1,2}:Finset (Fin 7))
    let small := fun h (i:T) => P h i
    let large := fun h (i:↥(univ \ T)) => P h i
    let n := (univ.image small).card
    5 ≤ (univ.image large).card∧3 ≤ n∧n ≤ 5∧
    (∀ A:Finset (Fin 6),(∀ i ∈ A,∀ j ∈ A,small i=small j)→A.card ≤ 3)∧
    (n=5→∃ a b:Fin 3→Fin 7,Injective a∧Injective b∧
      (∀ i,a i ∈ T)∧(∀ i,b i ∈ T)∧
      (∀ σ:Equiv.Perm (Fin 3),σ≠Equiv.refl _→∃ h,∀ i,P h (a i)=b (σ i))∧
      (∀ i j,X (a i) + Y (b i)=X (a j) + Y (b j))∧
      Injective U∧
      univ.image U =
        (univ.filter (fun p:Fin 3 × Fin 3 => p.1≠p.2 ∨ p=(0,0))).image
          (fun p => X (a p.1) + Y (b p.2)))

def H4 : Prop :=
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
    (∀ h i,(P h i).val < 3↔i.val < 3)∧
    (∀ i,P 1 i=i↔i.val < 4)∧
    (∀ i j:Fin 7,i < j→(i.val < 3↔j.val < 3) →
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
    let T := ({0,1,2}:Finset (Fin 7))
    let small := fun h (i:T) => P h i
    let large := fun h (i:↥(univ \ T)) => P h i
    let n := (univ.image small).card
    5 ≤ (univ.image large).card∧3 ≤ n∧n ≤ 5∧
    (∀ A:Finset (Fin 6),(∀ i ∈ A,∀ j ∈ A,small i=small j)→A.card ≤ 3)∧
    (n=5→∃ a b:Fin 3→Fin 7,Injective a∧Injective b∧
      (∀ i,a i ∈ T)∧(∀ i,b i ∈ T)∧
      (∀ σ:Equiv.Perm (Fin 3),σ≠Equiv.refl _→∃ h,∀ i,P h (a i)=b (σ i))∧
      (∀ i j,X (a i) + Y (b i)=X (a j) + Y (b j))∧
      Injective U∧
      univ.image U =
        (univ.filter (fun p:Fin 3 × Fin 3 => p.1≠p.2 ∨ p=(0,0))).image
          (fun p => X (a p.1) + Y (b p.2)))

open J J.PCut

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  let Match (P S : Fin 6 → Equiv.Perm (Fin 7)) (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ) :=
    (∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)) ∧
    (∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) ∧
    (Injective X) ∧
    (Injective Y) ∧
    (Injective Z) ∧
    (Injective W) ∧
    (Injective (fun i => X i - Z i)) ∧
    (6 ≤ (univ.image fun i => X i + Y i).card) ∧
    (Injective c) ∧
    (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
    (let u := fun h i => Z i + Y (P h i)
        ∀ h k, h ≠ k → ∀ i,
          ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
          (∃ b, u k b = u h i) →
          ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)

  /- For an additive chart, a full m-by-m block with all m! matchings
  would require m² symbols, with multiplicities. -/
  have block_cap {I H B : Type} [Fintype I] [Fintype B]
      (P S : H → Equiv.Perm I) (X Y : I → ℚ)
      (xi : Injective X) (yi : Injective Y)
      (law : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
      (a b : B → I) (ai : Injective a) (bi : Injective b)
      (full : ∀ σ : Equiv.Perm B, ∃ h, ∀ i, P h (a i) = b (σ i)) :
      Fintype.card B * Fintype.card B ≤ Fintype.card I := by
    let v := fun p : B × B => X (a p.1) + Y (b p.2)
    have mono (r : ℚ) : ∃ h, ∀ p, v p = r → P h (a p.1) = b p.2 := by
      let D := {p : B × B // v p = r}
      let left := fun p : D => p.1.1
      let right := fun p : D => p.1.2
      have l : Injective left := by
        intro p q e
        apply Subtype.ext
        refine Prod.ext e (bi (yi ?_))
        have eq := p.2.trans q.2.symm
        dsimp only [v] at eq
        change p.1.1 = q.1.1 at e
        rw [e] at eq
        exact add_left_cancel eq
      have r' : Injective right := by
        intro p q e
        apply Subtype.ext
        refine Prod.ext (ai (xi ?_)) e
        have eq := p.2.trans q.2.symm
        dsimp only [v] at eq
        change p.1.2 = q.1.2 at e
        rw [e] at eq
        exact add_right_cancel eq
      obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair left right l r'
      obtain ⟨h,f⟩ := full σ
      refine ⟨h,fun p hp => ?_⟩
      exact (f _).trans (congrArg b (hσ ⟨p,hp⟩))
    choose h hs using mono
    let sym := fun p : B × B => S (h (v p)) (a p.1)
    have e (p) : v p = X (sym p) + Y (sym p) := by
      have eq := law (h (v p)) (a p.1)
      rw [hs (v p) p rfl] at eq
      exact eq
    have inj : Injective sym := by
      intro p q same
      have val : v p = v q := by rw [e p,e q,same]
      unfold sym at same
      rw [val] at same
      have l := (S _).injective same
      refine Prod.ext (ai l) (bi (yi ?_))
      dsimp only [v] at val
      rw [l] at val
      exact add_left_cancel val
    simpa only [Fintype.card_prod] using Fintype.card_le_of_injective sym inj

  /- On a three-row invariant component, one small matching repeats. -/
  have triple_repeat {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c)
      (T : Finset (Fin 7)) (three : T.card = 3)
      (st : ∀ h i, P h i ∈ T ↔ i ∈ T) :
      ∃ g h, g ≠ h ∧ ∀ i ∈ T, P g i = P h i := by
    let L := fun h => (P h).subtypePerm (st h)
    have n : Fintype.card (Equiv.Perm ↥T) = 6 := by
      rw [Fintype.card_perm,Fintype.card_coe,three]
      decide
    by_contra! no
    have inj : Injective L := by
      intro g h eq
      by_contra ne
      obtain ⟨i,hi,e⟩ := no g h ne
      exact e (congrArg (fun σ : Equiv.Perm ↥T => (σ ⟨i,hi⟩ : Fin 7)) eq)
    have sur : Surjective L :=
      (Fintype.bijective_iff_injective_and_card L).mpr ⟨inj,by rw [n,Fintype.card_fin]⟩ |>.2
    have full (σ : Equiv.Perm ↥T) : ∃ h, ∀ i : T, P h i = (σ i : Fin 7) := by
      obtain ⟨h,rfl⟩ := sur σ
      exact ⟨h,fun _ => rfl⟩
    have bad := block_cap P S X Y m.2.2.1 m.2.2.2.1 m.1 _ _ Subtype.val_injective Subtype.val_injective full
    rw [Fintype.card_coe,three,Fintype.card_fin] at bad
    omega

  have linear_labels {R : Type} [Fintype R] (f g : R → ℚ)
      (h : ∀ t : ℚ → ℕ, (∑ i, t (f i)) = ∑ i, t (g i)) :
      ∃ σ : Equiv.Perm R, ∀ i, f i = g (σ i) := by
    have occ (z : ℚ) : Fintype.card {i // f i = z} = Fintype.card {i // g i = z} := by
      rw [Fintype.card_subtype,Fintype.card_subtype]
      simpa only [sum_boole,Nat.cast_id] using h (fun u => if u = z then 1 else 0)
    let e := fun z => Fintype.equivOfCardEq (occ z)
    exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

  have perm_on {R I : Type} [Fintype R] (a : R → I)
      (b : R → I) (bi : Injective b) (sub : ∀ i, ∃ j, a j = b i) :
      ∃ σ : Equiv.Perm R, ∀ i, b i = a (σ i) := by
    choose f hf using sub
    have inj : Injective f := by
      intro i j h
      apply bi
      rw [← hf,← hf,h]
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩),fun i => (hf i).symm⟩

  let Row := Fin 7
  let Lab := Fin 6
  let Fam := Lab → Equiv.Perm Row
  let fixed (P : Fam) (h g : Lab) := univ.filter fun i => P h i = P g i
  let drift (P : Fam) (h g : Lab) := univ.filter fun i => P h i ≠ P g i
  let v (P : Fam) (Y Z : Row → ℚ) (h : Lab) (i : Row) := Z i + Y (P h i)
  let bothTargets (c : Lab → ℚ) (h g : Lab) :=
    ((univ.erase h).erase g).image c

  have mem_fixed {P : Fam} {h g : Lab} {i : Row} :
      i ∈ fixed P h g ↔ P h i = P g i := by simp [fixed]
  have mem_drift {P : Fam} {h g : Lab} {i : Row} :
      i ∈ drift P h g ↔ P h i ≠ P g i := by simp [drift]

  have drift_card (P : Fam) (h g : Lab) :
      (drift P h g).card = 7 - (fixed P h g).card := by
    have eq : drift P h g = univ \ fixed P h g := by ext; simp [mem_fixed,mem_drift]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

  have locked {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) {h g : Lab} (ne : h ≠ g) :
      Set.InjOn (v P Y Z h) ↑(fixed P h g) ∧
      (fixed P h g).image (v P Y Z h) ⊆ bothTargets c h g ∧
      (fixed P h g).card ≤ 4 := by
    have fix (i) (hi : i ∈ fixed P h g) : v P Y Z g i = v P Y Z h i := by
      simp only [v,mem_fixed.mp hi]
    have inj : Set.InjOn (v P Y Z h) ↑(fixed P h g) := by
      intro i hi j hj eq
      by_contra ij
      exact m.2.2.2.2.2.2.2.2.2.2 h g ne i (Or.inr ⟨i,j,ij,rfl,eq.symm⟩)
        ⟨i,fix i hi⟩ (Or.inr ⟨i,j,ij,fix i hi,(fix j hj).trans eq.symm⟩)
    have sub : (fixed P h g).image (v P Y Z h) ⊆ bothTargets c h g := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have target : ∃ j, c j = v P Y Z h i := by
        by_contra! miss
        exact m.2.2.2.2.2.2.2.2.2.2 h g ne i (Or.inl miss) ⟨i,fix i hi⟩ (Or.inl miss)
      obtain ⟨j,e⟩ := target
      have jh := (m.2.2.2.2.2.2.2.2.2.1 h j).mp ⟨i,e.symm⟩
      have jg := (m.2.2.2.2.2.2.2.2.2.1 g j).mp ⟨i,(fix i hi).trans e.symm⟩
      exact mem_image.mpr ⟨j,mem_erase.mpr ⟨jg,mem_erase.mpr ⟨jh,mem_univ _⟩⟩,e⟩
    have le := card_le_card sub
    unfold bothTargets at le
    rw [card_image_of_injOn inj,card_image_of_injective _ m.2.2.2.2.2.2.2.2.1,
      card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
    exact ⟨inj,sub,le⟩

  /- The two matchings have the same multiset of additive symbols after
  deleting all common cells, even if there is a symbol tie. -/
  have same_mass {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) (h g : Lab) (f : ℚ → ℕ) :
      (∑ i ∈ drift P h g, f (X i + Y (P h i))) =
        ∑ i ∈ drift P h g, f (X i + Y (P g i)) := by
    let u := fun a i => f (X i + Y (P a i))
    have tot (k) : ∑ i, u k i = ∑ i, f (X i + Y i) := by
      simp only [u,m.1]
      exact Equiv.sum_comp (S k) (fun i => f (X i + Y i))
    have eq := (tot h).trans (tot g).symm
    have fx : (∑ i ∈ fixed P h g, u h i) = ∑ i ∈ fixed P h g, u g i := by
      apply sum_congr rfl
      intro i hi
      simp only [u,mem_fixed.mp hi]
    have set : drift P h g = univ \ fixed P h g := by ext; simp [mem_fixed,mem_drift]
    rw [← sum_sdiff (subset_univ (fixed P h g)),
        ← sum_sdiff (f:=u g) (subset_univ (fixed P h g)),fx,add_left_inj,← set] at eq
    exact eq

  have same_symbol {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) (h g : Lab) (i : Row)
      (hi : i ∈ drift P h g) :
      ∃ j ∈ drift P h g, X j + Y (P g j) = X i + Y (P h i) := by
    have e := same_mass m h g (fun a => if a = X i + Y (P h i) then 1 else 0)
    simp only [sum_boole,Nat.cast_id] at e
    have pos : 0 < ((drift P h g).filter fun j => X j + Y (P h j) = X i + Y (P h i)).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    rw [e] at pos
    obtain ⟨j,hj⟩ := card_pos.mp pos
    exact ⟨j,mem_filter.mp hj⟩

  /- A cell in the moving part cannot share a projected value with the
  same row, column or primary symbol. When at most four rows move, there
  is consequently at most one mate on the other side. -/
  have one_mate {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) {h g : Lab}
      (few : (drift P h g).card ≤ 4) {i : Row} (hi : i ∈ drift P h g) :
      ((drift P h g).filter fun j => v P Y Z g j = v P Y Z h i).card ≤ 1 := by
    let j := (P g).symm (P h i)
    have col : P g j = P h i := (P g).apply_symm_apply _
    have ij : i ≠ j := fun e => mem_drift.mp hi (col.symm.trans (congrArg (P g) e.symm))
    have hj : j ∈ drift P h g := by
      apply mem_drift.mpr
      intro e
      exact ij ((P h).injective (e.trans col).symm)
    obtain ⟨k,hk,symb⟩ := same_symbol m h g i hi
    have ik : i ≠ k := by
      intro e
      subst k
      exact mem_drift.mp hi (m.2.2.2.1 (add_left_cancel symb).symm)
    have jk : j ≠ k := by
      intro e
      subst k
      rw [col] at symb
      exact ij (m.2.2.1 (add_right_cancel symb)).symm
    let D := ({i,j,k} : Finset Row)
    have sub : D ⊆ drift P h g := by
      simp only [D,insert_subset_iff,singleton_subset_iff,hi,hj,hk,and_self]
    have size : D.card = 3 := by simp [D,ij,ik,jk]
    have excl (l : Row) (hl : l ∈ D) : v P Y Z g l ≠ v P Y Z h i := by
      intro e
      unfold v at e
      simp only [D,mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl|rfl
      · exact mem_drift.mp hi (m.2.2.2.1 (add_left_cancel e).symm)
      · rw [col] at e
        exact ij (m.2.2.2.2.1 (add_right_cancel e)).symm
      · apply ik
        apply m.2.2.2.2.2.2.1
        dsimp only
        linarith only [symb,e]
    have small := card_le_card (show ((drift P h g).filter fun l => v P Y Z g l = v P Y Z h i)
        ⊆ drift P h g \ D from fun l hl => mem_sdiff.mpr
          ⟨(mem_filter.mp hl).1,fun bad => excl l bad (mem_filter.mp hl).2⟩)
    rw [card_sdiff_of_subset sub,size] at small
    omega

  have choice2 (L : Fam) (T : Finset Row) (two : T.card = 2)
      (stable : ∀ h i, L h i ∈ T ↔ i ∈ T) :
      ∃ f : Fin 3 → Lab, Injective f ∧ ∀ h g, ∀ i ∈ T, L (f h) i = L (f g) i := by
    let r := fun h => (L h).subtypePerm (stable h)
    have n : Fintype.card (Equiv.Perm ↥T) * 2 < Fintype.card Lab := by
      rw [Fintype.card_perm,Fintype.card_coe,two]
      decide
    obtain ⟨p,hp⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card r n
    let A := univ.filter fun h => r h = p
    obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 3) ≤ Fintype.card ↥A by
        rw [Fintype.card_fin,Fintype.card_coe]
        exact hp)
    refine ⟨fun t => (d t).val,Subtype.val_injective.comp d.injective,?_⟩
    intro h g i hi
    have eq := ((mem_filter.mp (d h).property).2).trans ((mem_filter.mp (d g).property).2).symm
    exact congrArg (fun σ : Equiv.Perm ↥T => (σ ⟨i,hi⟩ : Row)) eq

  have common_count {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) {h g : Lab} (ne : h ≠ g) :
      (bothTargets c h g).card = 4 := by
    unfold bothTargets
    rw [card_image_of_injective _ m.2.2.2.2.2.2.2.2.1,
      card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

  let outside (P : Fam) (Y Z : Row → ℚ) (c : Lab → ℚ) (h g : Lab) :=
    bothTargets c h g \ (fixed P h g).image (v P Y Z h)

  have omitted_count {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) {h g : Lab} (ne : h ≠ g) :
      (outside P Y Z c h g).card = (drift P h g).card - 3 := by
    obtain ⟨inj,sub,_⟩ := locked m ne
    unfold outside
    rw [card_sdiff_of_subset sub,common_count m ne,card_image_of_injOn inj,drift_card]
    omega

  have missed_eq {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) {h g : Lab} (ne : h ≠ g) (x : ℚ) :
      x ∈ outside P Y Z c h g ↔
        (∃ i ∈ drift P h g, v P Y Z h i = x) ∧ (∃ j ∈ drift P h g, v P Y Z g j = x) := by
    constructor
    · intro hx
      obtain ⟨mem,absent⟩ := mem_sdiff.mp hx
      obtain ⟨u,hu,eu⟩ := mem_image.mp mem
      obtain ⟨ug,ur⟩ := mem_erase.mp hu
      obtain ⟨uh,_⟩ := mem_erase.mp ur
      obtain ⟨i,hi⟩ := (m.2.2.2.2.2.2.2.2.2.1 h u).mpr uh
      obtain ⟨j,hj⟩ := (m.2.2.2.2.2.2.2.2.2.1 g u).mpr ug
      refine ⟨⟨i,mem_drift.mpr (fun e => absent (mem_image.mpr ⟨i,mem_fixed.mpr e,hi.trans eu⟩)),
        hi.trans eu⟩,⟨j,mem_drift.mpr ?_,hj.trans eu⟩⟩
      intro e
      apply absent
      refine mem_image.mpr ⟨j,mem_fixed.mpr e,?_⟩
      unfold v
      rw [e,hj,eu]
    · rintro ⟨⟨i,hi,rfl⟩,⟨j,hj,e⟩⟩
      have target : ∃ u, c u = v P Y Z h i := by
        by_contra! bad
        exact m.2.2.2.2.2.2.2.2.2.2 h g ne i (Or.inl bad) ⟨j,e⟩ (Or.inl bad)
      obtain ⟨u,eu⟩ := target
      have uh := (m.2.2.2.2.2.2.2.2.2.1 h u).mp ⟨i,eu.symm⟩
      have ug := (m.2.2.2.2.2.2.2.2.2.1 g u).mp ⟨j,e.trans eu.symm⟩
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨u,mem_erase.mpr
        ⟨ug,mem_erase.mpr ⟨uh,mem_univ _⟩⟩,eu⟩,?_⟩
      intro bad
      obtain ⟨k,hk,a⟩ := mem_image.mp bad
      have b : v P Y Z g k = v P Y Z h i := by
        unfold v
        rw [← (mem_fixed.mp hk)]
        exact a
      have ik : i ≠ k := fun eq => mem_drift.mp hi (eq.symm ▸ mem_fixed.mp hk)
      have jk : j ≠ k := fun eq => mem_drift.mp hj (eq.symm ▸ mem_fixed.mp hk)
      exact m.2.2.2.2.2.2.2.2.2.2 h g ne i (Or.inr ⟨i,k,ik,rfl,a⟩) ⟨j,e⟩ (Or.inr ⟨j,k,jk,e,b⟩)

  let cross (P : Fam) (Y Z : Row → ℚ) (h g : Lab) (p : Row × Row) :=
    p.1 ∈ drift P h g ∧ p.2 ∈ drift P h g ∧ v P Y Z h p.1 = v P Y Z g p.2

  have no_cross {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) {h g : Lab} (ne : h ≠ g)
      (three : (drift P h g).card = 3) :
      ¬∃ p, cross P Y Z h g p := by
    rintro ⟨⟨i,j⟩,hi,hj,e⟩
    have yes := (missed_eq m ne _).mpr ⟨⟨i,hi,rfl⟩,⟨j,hj,e.symm⟩⟩
    have pos := card_pos.mpr (show (outside P Y Z c h g).Nonempty from ⟨_,yes⟩)
    rw [omitted_count m ne,three] at pos
    omega

  have unique_cross {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) {h g : Lab} (ne : h ≠ g)
      (four : (drift P h g).card = 4) :
      ∃! p, cross P Y Z h g p := by
    have one := omitted_count m ne
    rw [four] at one
    obtain ⟨x,hx⟩ := card_eq_one.mp one
    obtain ⟨⟨i,hi,a⟩,⟨j,hj,b⟩⟩ := (missed_eq m ne x).mp (by rw [hx]; simp)
    refine ⟨(i,j),⟨hi,hj,a.trans b.symm⟩,?_⟩
    rintro ⟨k,l⟩ ⟨hk,hl,e⟩
    have val := (missed_eq m ne _).mpr ⟨⟨k,hk,rfl⟩,⟨l,hl,e.symm⟩⟩
    rw [hx,mem_singleton] at val
    have sym : drift P g h = drift P h g := by ext; simp [mem_drift,ne_comm]
    have left := one_mate (Y:=Y) (Z:=Z) (h:=g) (g:=h) (i:=j) m
      (by rw [sym,four]) (by rw [sym];exact hj)
    rw [sym] at left
    have right := one_mate m four.le hi
    apply Prod.ext
    · exact card_le_one.mp left _ (mem_filter.mpr ⟨hk,val.trans b.symm⟩)
        _ (mem_filter.mpr ⟨hi,a.trans b.symm⟩)
    · exact card_le_one.mp right _ (mem_filter.mpr ⟨hl,e.symm.trans (val.trans a.symm)⟩)
        _ (mem_filter.mpr ⟨hj,b.trans a.symm⟩)

  have cut_small (P : Fam) (move : ∀ i, ∃ h, P h i ≠ i)
      (disc : ¬∀ T : Finset Row, (∀ h i, P h i ∈ T ↔ i ∈ T) → T = ∅ ∨ T = univ) :
      ∃ T : Finset Row, (T.card = 2 ∨ T.card = 3) ∧ ∀ h i, P h i ∈ T ↔ i ∈ T := by
    push Not at disc
    obtain ⟨T,st,ne,nu⟩ := disc
    have low (B : Finset Row) (pos : B ≠ ∅) (s : ∀ h i, P h i ∈ B ↔ i ∈ B) :
        2 ≤ B.card := by
      have p := card_pos.mpr (nonempty_iff_ne_empty.mpr pos)
      by_contra! small
      obtain ⟨i,rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
      obtain ⟨h,hh⟩ := move i
      exact hh (mem_singleton.mp ((s h i).mpr (mem_singleton_self _)))
    have size := low T ne.ne_empty st
    by_cases large : T.card > 3
    · have cs : ∀ h i, P h i ∈ Tᶜ ↔ i ∈ Tᶜ := by simp only [mem_compl,st,implies_true]
      have l := low Tᶜ (by simpa using nu) cs
      have e := card_compl T
      rw [Fintype.card_fin] at e
      exact ⟨Tᶜ,by omega,cs⟩
    exact ⟨T,by omega,st⟩

  have third_on {P S : Fam} (X Y : Fin 7 → ℚ) (xi : Injective X) (yi : Injective Y)
      (law : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
      (T : Finset (Fin 7)) (two : T.card = 2) (H : Fin 3 → Fin 6) (hi : Injective H)
      (common : ∀ h g, ∀ i ∈ T, P (H h) i = P (H g) i) :
      ∃ h g, h ≠ g ∧ (∀ i ∈ T, P h i = P g i) ∧ 3 ≤ (univ.filter fun i => P h i = P g i).card := by
    let B := univ \ T
    have n : Fintype.card ↥B = 5 := by
      rw [Fintype.card_coe]
      dsimp [B]
      rw [card_sdiff_of_subset (subset_univ _),two,card_univ,Fintype.card_fin]
    let a : Fin 5 ≃ ↥B := (Fintype.equivFinOfCardEq n).symm
    let l := fun i => (a i).val
    have li : Injective l := Subtype.val_injective.comp a.injective
    have lb (i) : l i ∈ B := (a i).property
    have sur (p) (hp : p ∈ B) : ∃ i, l i = p := by
      obtain ⟨i,e⟩ := a.surjective ⟨p,hp⟩
      exact ⟨i,congrArg Subtype.val e⟩
    have img : univ.image l = B := by
      ext p
      exact ⟨fun h => by obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact lb i,
        fun h => by obtain ⟨i,rfl⟩ := sur p h; exact mem_image_of_mem _ (mem_univ _)⟩
    let C := fun h i => P (H h) (l i)
    have ci (h) : Injective (C h) := (P (H h)).injective.comp li
    have sub (h i) : ∃ j, C 0 j = C h i := by
      let p := (P (H 0)).symm (C h i)
      have e : P (H 0) p = C h i := (P _).apply_symm_apply _
      have hp : p ∈ B := by
        refine mem_sdiff.mpr ⟨mem_univ _, fun ht => ?_⟩
        have t : p = l i := (P (H h)).injective ((common h 0 p ht).trans e)
        exact (mem_sdiff.mp (lb i)).2 (t ▸ ht)
      obtain ⟨j,hj⟩ := sur p hp
      exact ⟨j,(congrArg (P (H 0)) hj).trans e⟩
    choose Q hQ using fun h => perm_on (C 0) (C h) (ci h) (sub h)
    let U := fun h i => X i + Y (P (H h) i)
    have sum (h) (t : ℚ → ℕ) : ∑ i, t (U h (l i)) = ∑ i, t (U 0 (l i)) := by
      have all (k) : ∑ i, t (U k i) = ∑ i, t (X i + Y i) := by
        simp only [U,law]
        exact Equiv.sum_comp (S (H k)) (fun i => t (X i + Y i))
      have same : ∑ i ∈ T, t (U h i) = ∑ i ∈ T, t (U 0 i) := by
        apply sum_congr rfl
        intro i e
        simp only [U,common h 0 i e]
      have eq := (all h).trans (all 0).symm
      rw [← sum_sdiff (subset_univ T),← sum_sdiff (f:=fun i => t (U 0 i)) (subset_univ T),
        same,add_left_inj] at eq
      change ∑ i ∈ B, t (U h i) = ∑ i ∈ B, t (U 0 i) at eq
      rw [← img,sum_image li.injOn,sum_image li.injOn] at eq
      exact eq
    choose K hK using fun h => linear_labels (fun i => U h (l i)) (fun i => U 0 (l i)) (sum h)
    obtain ⟨h,g,ne,i,e⟩ := Five.share (X ∘ l) (Y ∘ C 0) (fun i => -U 0 (l i))
      (xi.comp li) (yi.comp (ci 0)) Q K (by
        intro h i
        simp only [Function.comp_apply,← hQ,← hK]
        exact add_neg_cancel _)
    refine ⟨H h,H g,hi.ne ne,common h g,?_⟩
    have ig : l i ∉ T := (mem_sdiff.mp (lb i)).2
    have card : (insert (l i) T).card = 3 := by rw [card_insert_of_notMem ig,two]
    rw [← card]
    apply card_le_card
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hj with rfl|hz
    · exact (hQ h i).trans ((congrArg (C 0) e).trans (hQ g i).symm)
    exact common h g _ hz

  have anchor_on {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c)
      (T : Finset Row) (size : T.card = 2 ∨ T.card = 3)
      (stable : ∀ h i, P h i ∈ T ↔ i ∈ T) :
      ∃ h g, h ≠ g ∧ T ⊆ fixed P h g ∧
        ((fixed P h g).card = 3 ∨ (fixed P h g).card = 4) := by
    have high : ∃ h g, h ≠ g ∧ T ⊆ fixed P h g ∧ 3 ≤ (fixed P h g).card := by
      rcases size with two|three
      · obtain ⟨f,fi,common⟩ := choice2 P T two stable
        obtain ⟨h,g,ne,sub,yes⟩ := third_on X Y m.2.2.1 m.2.2.2.1 m.1 T two f fi common
        exact ⟨h,g,ne,fun i hi => mem_fixed.mpr (sub i hi),yes⟩
      obtain ⟨h,g,ne,yes⟩ := triple_repeat m T three stable
      have sub : T ⊆ fixed P h g := fun i hi => mem_fixed.mpr (yes i hi)
      exact ⟨h,g,ne,sub,three ▸ (card_le_card sub)⟩
    obtain ⟨h,g,ne,sub,bound⟩ := high
    have upper := (locked m ne).2.2
    exact ⟨h,g,ne,sub,by omega⟩

  have rank (a : Equiv.Perm Row) (T : Finset Row)
      (down : ∀ {i j}, i ≤ j → a j ∈ T → a i ∈ T) (i : Row) :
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

  have order_pair (T F : Finset Row) (sub : T ⊆ F) (X : Row → ℚ) (xi : Injective X) :
      ∃ a : Equiv.Perm Row, (∀ i, a i ∈ T ↔ i.val < T.card) ∧
        (∀ i, a i ∈ F ↔ i.val < F.card) ∧
        ∀ i j : Row, i < j → (i.val < T.card ↔ j.val < T.card) →
        (i.val < F.card ↔ j.val < F.card) → X (a i) < X (a j) := by
    let f := fun i : Row => if i ∈ T then (0 : ℕ) else if i ∈ F then 1 else 2
    let r := fun i : Row => toLex (f i,X i)
    let a := Tuple.sort r
    have mono {i j : Row} (ij : i ≤ j) :
        f (a i) ≤ f (a j) ∧ (f (a i) = f (a j) → X (a i) ≤ X (a j)) :=
      Prod.Lex.toLex_le_toLex'.mp (Tuple.monotone_sort r ij)
    have left : ∀ i, a i ∈ T ↔ i.val < T.card := by
      apply rank
      intro i j ij yes
      by_contra no
      have le := (mono ij).1
      simp only [f,yes,no,if_true,if_false] at le
      split at le <;> omega
    have right : ∀ i, a i ∈ F ↔ i.val < F.card := by
      apply rank
      intro i j ij yes
      by_contra no
      have nt : a i ∉ T := fun h => no (sub h)
      have le := (mono ij).1
      simp only [f,yes,no,nt,if_true,if_false] at le
      split at le <;> omega
    refine ⟨a,left,right,?_⟩
    intro i j ij e d
    have eq : f (a i) = f (a j) := by simp only [f,left,right,e,d]
    exact lt_of_le_of_ne ((mono ij.le).2 eq) (xi.ne (a.injective.ne ij.ne))

  let labels (P : Fam) (a : Equiv.Perm Row) (f : Equiv.Perm Lab) : Fam :=
    fun h => (a.trans (P (f h))).trans (a.trans (P (f 0))).symm

  have base (P : Fam) (a : Equiv.Perm Row) (f : Equiv.Perm Lab) :
      labels P a f 0 = Equiv.refl Row := by
    apply Equiv.ext
    intro i
    exact (a.trans (P (f 0))).symm_apply_apply i

  have reconnect (P : Fam) (a : Equiv.Perm Row) (f : Equiv.Perm Lab) (h i) :
      P (f 0) (a (labels P a f h i)) = P (f h) (a i) :=
    (a.trans (P (f 0))).apply_symm_apply _

  let shift (P : Fam) (a : Equiv.Perm Row) (f : Equiv.Perm Lab) (Y : Row → ℚ) :=
    fun i => Y (P (f 0) (a i))

  have reindex {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) (a : Equiv.Perm Row) (f : Equiv.Perm Lab) :
      Match (labels P a f) (labels S a f) (X ∘ a) (shift P a f Y)
        (Z ∘ a) (shift P a f W) (c ∘ f) := by
    have u (i : Row) :
        X (a i) + shift P a f Y i = X (S (f 0) (a i)) + Y (S (f 0) (a i)) := m.1 _ _
    have sz : (univ.image (fun i => X i + Y i)) ⊆
        univ.image (fun i => X (a i) + shift P a f Y i) := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      obtain ⟨j,rfl⟩ := (S (f 0)).surjective i
      obtain ⟨k,rfl⟩ := a.surjective j
      exact mem_image.mpr ⟨k,mem_univ _,u k⟩
    refine ⟨?_,?_,m.2.2.1.comp a.injective,m.2.2.2.1.comp ((P _).injective.comp a.injective),
      m.2.2.2.2.1.comp a.injective,m.2.2.2.2.2.1.comp ((P _).injective.comp a.injective),
      m.2.2.2.2.2.2.1.comp a.injective,m.2.2.2.2.2.2.2.1.trans (card_le_card sz),m.2.2.2.2.2.2.2.2.1.comp f.injective,?_,?_⟩
    · intro h i
      simp only [Function.comp_apply,shift,reconnect,m.1]
    · intro h i
      simp only [Function.comp_apply,shift,reconnect,m.2.1]
    · intro h j
      simp only [Function.comp_apply,shift,reconnect]
      constructor
      · rintro ⟨i,hi⟩
        exact fun e => (m.2.2.2.2.2.2.2.2.2.1 (f h) (f j)).mp ⟨a i,hi⟩ (congrArg f e)
      intro ne
      obtain ⟨k,hk⟩ := (m.2.2.2.2.2.2.2.2.2.1 (f h) (f j)).mpr (f.injective.ne ne)
      obtain ⟨i,rfl⟩ := a.surjective k
      exact ⟨i,hk⟩
    · dsimp only [Function.comp_apply,shift]
      simp only [reconnect]
      intro h k ne i lh shared rk
      apply m.2.2.2.2.2.2.2.2.2.2 (f h) (f k) (f.injective.ne ne) (a i)
      · rcases lh with miss|⟨s,t,n,x,y⟩
        · left
          intro j
          obtain ⟨l,rfl⟩ := f.surjective j
          exact miss l
        exact Or.inr ⟨a s,a t,a.injective.ne n,x,y⟩
      · obtain ⟨l,eq⟩ := shared
        exact ⟨a l,eq⟩
      rcases rk with miss|⟨s,t,n,x,y⟩
      · left
        intro j
        obtain ⟨l,rfl⟩ := f.surjective j
        exact miss l
      exact Or.inr ⟨a s,a t,a.injective.ne n,x,y⟩

  have pair_order (h g : Lab) (ne : h ≠ g) : ∃ f : Equiv.Perm Lab, f 0 = h ∧ f 1 = g := by
    let u := fun b : Bool => if b then (0 : Lab) else 1
    let v := fun b : Bool => if b then h else g
    have ui : Injective u := by
      intro x y
      cases x <;> cases y <;> simp [u,Lab]
    have vi : Injective v := by
      intro x y
      cases x <;> cases y <;> simp [v,ne,ne.symm]
    obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair u v ui vi
    exact ⟨f,hf true,hf false⟩

  let Ordered (k l : ℕ) (P S : Fam) (X Y Z W : Row → ℚ) (c : Lab → ℚ) : Prop :=
    Match P S X Y Z W c ∧
    (k = 2 ∨ k = 3) ∧
    (l = 3 ∨ l = 4) ∧
    (P 0 = Equiv.refl _) ∧
    (S 0 = Equiv.refl _) ∧
    (∀ h i, (P h i).val < k ↔ i.val < k) ∧
    (∀ i, P 1 i = i ↔ i.val < l) ∧
    (∀ i j : Row, i < j → (i.val < k ↔ j.val < k) →
          (i.val < l ↔ j.val < l) → X i < X j)

  have canonical {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) (move : ∀ i, ∃ h, P h i ≠ i)
      (disc : ¬∀ T : Finset Row, (∀ h i, P h i ∈ T ↔ i ∈ T) → T = ∅ ∨ T = univ) :
      ∃ k l P S X Y Z W c, Ordered k l P S X Y Z W c := by
    obtain ⟨T,small,st⟩ := cut_small P move disc
    obtain ⟨h,g,ne,sub,wide⟩ := anchor_on m T small st
    obtain ⟨a,left,right,mono⟩ := order_pair T _ sub X m.2.2.1
    obtain ⟨f,f0,f1⟩ := pair_order h g ne
    refine ⟨_,_,_,_,_,_,_,_,_,reindex m a f,small,wide,base _ _ _,base _ _ _,?_,?_,mono⟩
    · intro u i
      rw [← left,← left,← st (f 0),reconnect,st]
    intro i
    rw [← right,mem_fixed,← a.injective.eq_iff,← (P (f 0)).injective.eq_iff,
      reconnect,f0,f1,eq_comm]

  let Trio := Fin 3 → Lab

  have trio (A : Finset Lab) (large : 3 ≤ A.card) (i : Lab) (hi : i ∈ A) :
      ∃ t : Trio, Injective t ∧ (∀ j, t j ∈ A) ∧ t 0 = i := by
    have n : 1 < (A.erase i).card := by rw [card_erase_of_mem hi];omega
    obtain ⟨j,k,hj,hk,jk⟩ := one_lt_card_iff.mp n
    obtain ⟨ji,jm⟩ := mem_erase.mp hj
    obtain ⟨ki,km⟩ := mem_erase.mp hk
    refine ⟨![i,j,k],?_,?_,rfl⟩
    · intro u v e
      fin_cases u <;> fin_cases v <;>
        first | rfl | exact (ji e).elim | exact (ki e).elim | exact (jk e).elim |
              exact (ji e.symm).elim | exact (ki e.symm).elim | exact (jk e.symm).elim
    intro u
    fin_cases u
    · exact hi
    · exact jm
    · exact km

  have three_values {A B : Type} [DecidableEq A] [DecidableEq B]
      (f : Lab → A) (g : Lab → B)
      (unique : ∀ i j, f i = f j → g i = g j → i = j)
      (large : 5 ≤ (univ.image g).card)
      (deck : ∀ a b : Trio, Injective a → Injective b →
        (∀ i j, f (a i) = f (a j)) → (∀ i j, f (b i) = f (b j)) →
        ∀ i, ∃ j, g (a i) = g (b j)) :
      3 ≤ (univ.image f).card ∧
        ∀ C : Finset Lab, (∀ i ∈ C, ∀ j ∈ C, f i = f j) → C.card ≤ 3 := by
    have cap (C : Finset Lab) (same : ∀ i ∈ C, ∀ j ∈ C, f i = f j) : C.card ≤ 3 := by
      by_contra! big
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < C.card by omega)
      have er : 3 ≤ (C.erase i).card := by rw [card_erase_of_mem hi];omega
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (C.erase i).card by omega)
      obtain ⟨a,ai,ma,ia⟩ := trio C big.le i hi
      obtain ⟨b,bi,mb,_⟩ := trio _ er j hj
      have be (k) := (mem_erase.mp (mb k)).2
      obtain ⟨k,hk⟩ := deck a b ai bi (fun u v => same _ (ma u) _ (ma v))
        (fun u v => same _ (be u) _ (be v)) 0
      rw [ia] at hk
      exact (mem_erase.mp (mb k)).1 (unique _ _ (same i hi _ (be k)) hk).symm
    refine ⟨?_,cap⟩
    by_contra! small
    let C := univ.filter fun i => f i = f 0
    let D := univ \ C
    have sc : ∀ i ∈ C, ∀ j ∈ C, f i = f j :=
      fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have sd : ∀ i ∈ D, ∀ j ∈ D, f i = f j := by
      intro i hi j hj
      have n (k) (hk : k ∈ D) : f k ∈ (univ.image f).erase (f 0) := by
        exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _,e⟩),
          mem_image_of_mem _ (mem_univ k)⟩
      apply card_le_one.mp _ _ (n i hi) _ (n j hj)
      rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ _))]
      omega
    have cc := cap C sc
    have dc := cap D sd
    have count : D.card = 6 - C.card := by rw [show D = univ \ C from rfl,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have hit : univ.image g ⊆ D.image g := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      by_cases hi : i ∈ C
      · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < D.card by omega)
        obtain ⟨a,ai,ma,ia⟩ := trio C (by omega) i hi
        obtain ⟨b,bi,mb,_⟩ := trio D (by omega) j hj
        obtain ⟨k,hk⟩ := deck a b ai bi (fun u v => sc _ (ma u) _ (ma v))
          (fun u v => sd _ (mb u) _ (mb v)) 0
        rw [ia] at hk
        exact mem_image.mpr ⟨b k,mb k,hk.symm⟩
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
    have le := large.trans ((card_le_card hit).trans card_image_le)
    omega

  let proj (P : Fam) (T : Finset Row) (h : Lab) := fun i : T => P h i

  have deck_agree {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c)
      (T : Finset Row) (three : T.card = 3) (st : ∀ h i, P h i ∈ T ↔ i ∈ T)
      (f g : Trio) (fi : Injective f) (gi : Injective g)
      (fT : ∀ h k, proj P T (f h) = proj P T (f k))
      (gT : ∀ h k, proj P T (g h) = proj P T (g k)) :
      ∀ h, ∃ k, proj P (univ \ T) (f h) = proj P (univ \ T) (g k) := by
    let B := univ \ T
    have n : Fintype.card ↥B = 4 := by
      rw [Fintype.card_coe]
      dsimp [B]
      rw [card_sdiff_of_subset (subset_univ _),three,card_univ,Fintype.card_fin]
    let a : Fin 4 ≃ ↥B := (Fintype.equivFinOfCardEq n).symm
    let l := fun i => (a i).val
    have li : Injective l := Subtype.val_injective.comp a.injective
    have lb (i) : l i ∈ B := (a i).property
    have sur (p) (hp : p ∈ B) : ∃ i, l i = p := by
      obtain ⟨i,e⟩ := a.surjective ⟨p,hp⟩
      exact ⟨i,congrArg Subtype.val e⟩
    have img : univ.image l = B := by
      ext p
      exact ⟨fun h => by obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact lb i,
        fun h => by obtain ⟨i,rfl⟩ := sur p h; exact mem_image_of_mem _ (mem_univ _)⟩
    have sub (h i) : ∃ j, l j = P h (l i) := by
      exact sur _ (mem_sdiff.mpr ⟨mem_univ _,fun bad =>
        (mem_sdiff.mp (lb i)).2 ((st h _).mp bad)⟩)
    choose L hL using fun h => perm_on l (fun i => P h (l i)) ((P h).injective.comp li) (sub h)
    have deck (H : Trio) (hi : Injective H)
        (rest : ∀ h k, proj P T (H h) = proj P T (H k)) :
        ∃ z : Fin 4 → ℚ, ∃ K : Fin 3 → Equiv.Perm (Fin 4),
         (∀ h i, X (l i) + Y (l (L (H h) i)) = z (K h i)) ∧
         (∀ h k, h ≠ k → ∀ i j, L (H h) i = L (H k) i →
           L (H h) j = L (H k) j → i = j) := by
      have common (h k) (i) (e : i ∈ T) : P (H h) i = P (H k) i :=
        congrFun (rest h k) ⟨i,e⟩
      let U := fun h i => X i + Y (P (H h) i)
      have sum (h) (t : ℚ → ℕ) : ∑ i, t (U h (l i)) = ∑ i, t (U 0 (l i)) := by
        have all (k) : ∑ i, t (U k i) = ∑ i, t (X i + Y i) := by
          simp only [U,m.1]
          exact Equiv.sum_comp (S (H k)) (fun i => t (X i + Y i))
        have same : ∑ i ∈ T, t (U h i) = ∑ i ∈ T, t (U 0 i) := by
          apply sum_congr rfl
          intro i e
          simp only [U,common h 0 i e]
        have eq := (all h).trans (all 0).symm
        rw [← sum_sdiff (subset_univ T),← sum_sdiff (f:=fun i => t (U 0 i)) (subset_univ T),
          same,add_left_inj] at eq
        change ∑ i ∈ B, t (U h i) = ∑ i ∈ B, t (U 0 i) at eq
        rw [← img,sum_image li.injOn,sum_image li.injOn] at eq
        exact eq
      choose K hK using fun h => linear_labels (fun i => U h (l i)) (fun i => U 0 (l i)) (sum h)
      refine ⟨fun i => U 0 (l i),K,?_,?_⟩
      · intro h i
        rw [← hL]
        exact hK h i
      intro h k ne i j ei ej
      have sub : T ⊆ fixed P (H h) (H k) := fun i e => mem_fixed.mpr (common h k i e)
      have one : (fixed P (H h) (H k) \ T).card ≤ 1 := by
        rw [card_sdiff_of_subset sub,three]
        have le := (locked m (hi.ne ne)).2.2
        omega
      have fit (r) (eq : L (H h) r = L (H k) r) :
          l r ∈ fixed P (H h) (H k) \ T := by
        refine mem_sdiff.mpr ⟨mem_fixed.mpr ?_,(mem_sdiff.mp (lb r)).2⟩
        rw [hL,hL,eq]
      exact li (card_le_one.mp one _ (fit i ei) _ (fit j ej))
    obtain ⟨z,A,law,e⟩ := deck f fi fT
    obtain ⟨w,D,law',e'⟩ := deck g gi gT
    have same := Deck.unique (X ∘ l) (Y ∘ l) z w (m.2.2.1.comp li) (m.2.2.2.1.comp li)
      (L ∘ f) A (L ∘ g) D law law' e e'
    intro h
    obtain ⟨k,hk⟩ := same h
    refine ⟨k,?_⟩
    funext i
    obtain ⟨j,rfl⟩ := a.surjective i
    change P (f h) (l j) = P (g k) (l j)
    rw [hL,hL]
    exact congrArg l (hk j)

  have three_small {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c)
      (T : Finset Row) (three : T.card = 3) (st : ∀ h i, P h i ∈ T ↔ i ∈ T) :
      5 ≤ (univ.image (proj P (univ \ T))).card ∧
      3 ≤ (univ.image (proj P T)).card ∧
      ∀ C : Finset Lab, (∀ i ∈ C, ∀ j ∈ C, proj P T i = proj P T j) → C.card ≤ 3 := by
    have distinct : Injective P := by
      intro h k eq
      by_contra ne
      obtain ⟨i,hi⟩ := (m.2.2.2.2.2.2.2.2.2.1 h k).mpr (Ne.symm ne)
      rw [eq] at hi
      exact (m.2.2.2.2.2.2.2.2.2.1 k k).mp ⟨i,hi⟩ rfl
    have n : 5 ≤ (univ.image (proj P (univ \ T))).card := by
      have ind := (three_trades X Y Z W P S m.1 m.2.1
        (no_trade _ c m.2.2.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.2)).1
      obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp three
      exact five_large_both P S X Y m.2.2.1 m.2.2.2.1 distinct m.1 i j k ij jk ik.symm
        (fun h => Or.inl (st h)) ind
    refine ⟨n,three_values _ _ ?_ n (deck_agree m T three st)⟩
    intro i j t b
    apply distinct
    apply Equiv.ext
    intro k
    by_cases hk : k ∈ T
    · exact congrFun t ⟨k,hk⟩
    exact congrFun b ⟨k,mem_sdiff.mpr ⟨mem_univ _,hk⟩⟩
  let K := Fin 3
  let R := Fin 7
  let H := Fin 6
  let Grid := K × K

  let cell (X Y : R → ℚ) (a b : K → R) (p : Grid) := X (a p.1) + Y (b p.2)

  let completeExcept (P : H → Equiv.Perm R) (a b : K → R) :=
    ∀ σ : Equiv.Perm K, σ ≠ Equiv.refl K → ∃ h, ∀ i, P h (a i) = b (σ i)

  /- The chart on all cells except (k,k) has at most seven cells if
  every additive fibre on this punctured square fits in a matching. -/
  have puncture {a b : K → R} {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) (ai : Injective a) (bi : Injective b)
      (k : K) (fit : ∀ r : ℚ, ∃ h, ∀ p : Grid, p ≠ (k,k) →
        cell X Y a b p = r → P h (a p.1) = b p.2) : False := by
    choose h yes using fit
    let D := (univ : Finset Grid).erase (k,k)
    let sy := fun p : Grid => S (h (cell X Y a b p)) (a p.1)
    have law (p) (hp : p ∈ D) :
        cell X Y a b p = X (sy p) + Y (sy p) := by
      have e := m.1 (h (cell X Y a b p)) (a p.1)
      rw [yes _ _ (mem_erase.mp hp).1 rfl] at e
      exact e
    have inj : Set.InjOn sy D := by
      intro p hp q hq eq
      have val : cell X Y a b p = cell X Y a b q := by rw [law p hp,law q hq,eq]
      unfold sy at eq
      rw [val] at eq
      have e := (S _).injective eq
      apply Prod.ext (ai e)
      apply bi
      apply m.2.2.2.1
      unfold cell at val
      rw [e] at val
      exact add_left_cancel val
    have size := card_le_univ (D.image sy)
    rw [card_image_of_injOn inj] at size
    norm_num [D,Grid,R,K,card_erase_of_mem] at size

  have constant {a b : K → R} {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) (ai : Injective a) (bi : Injective b)
      (all : completeExcept P a b) (i j : K) :
      cell X Y a b (i,i) = cell X Y a b (j,j) := by
    by_contra diff
    have ij : i ≠ j := fun z => diff (by rw [z])
    have card : 0 < (((univ : Finset K).erase i).erase j).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,mem_univ _⟩),
        card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      decide
    obtain ⟨k,hk⟩ := card_pos.mp card
    have kj := (mem_erase.mp hk).1
    have ki := (mem_erase.mp (mem_erase.mp hk).2).1
    have elems : ({i,j,k} : Finset K) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      simp [K,ij,ki.symm,kj.symm]
    have exhaustive (q : K) : q = i ∨ q = j ∨ q = k := by
      simpa only [mem_insert,mem_singleton] using
        (show q ∈ ({i,j,k} : Finset K) by rw [elems];exact mem_univ _)
    apply puncture m ai bi k
    intro r
    let D := {p : Grid // p ≠ (k,k) ∧ cell X Y a b p = r}
    let left := fun p : D => p.1.1
    let right := fun p : D => p.1.2
    have l : Injective left := by
      intro p q e
      apply Subtype.ext
      refine Prod.ext e (bi (m.2.2.2.1 ?_))
      have t := p.2.2.trans q.2.2.symm
      unfold cell at t
      change p.1.1 = q.1.1 at e
      rw [e] at t
      exact add_left_cancel t
    have rr : Injective right := by
      intro p q e
      apply Subtype.ext
      refine Prod.ext (ai (m.2.2.1 ?_)) e
      have t := p.2.2.trans q.2.2.symm
      unfold cell at t
      change p.1.2 = q.1.2 at e
      rw [e] at t
      exact add_right_cancel t
    obtain ⟨σ,e⟩ := Equiv.Perm.exists_extending_pair left right l rr
    by_cases ne : σ = Equiv.refl _
    · subst σ
      have diag (x y) (n : (x,y) ≠ (k,k)) (v : cell X Y a b (x,y) = r) :
          x = y := e ⟨(x,y),n,v⟩
      by_cases yes : cell X Y a b (i,i) = r
      · have notj : cell X Y a b (j,j) ≠ r := fun eq => diff (yes.trans eq.symm)
        have swap : Equiv.swap j k ≠ Equiv.refl K := by
          intro eq
          have t := Equiv.congr_fun eq j
          simp [kj] at t
        obtain ⟨h,hh⟩ := all _ swap
        refine ⟨h,?_⟩
        rintro ⟨x,y⟩ n v
        dsimp only
        have xy := diag x y n v
        subst y
        rcases exhaustive x with h1|h1|h1 <;> subst x
        · simpa only [Equiv.swap_apply_of_ne_of_ne ij ki.symm] using hh i
        · exact (notj v).elim
        · exact (n rfl).elim
      · have swap : Equiv.swap i k ≠ Equiv.refl K := by
          intro eq
          have t := Equiv.congr_fun eq i
          simp [ki] at t
        obtain ⟨h,hh⟩ := all _ swap
        refine ⟨h,?_⟩
        rintro ⟨x,y⟩ n v
        dsimp only
        have xy := diag x y n v
        subst y
        rcases exhaustive x with h1|h1|h1 <;> subst x
        · exact (yes v).elim
        · simpa only [Equiv.swap_apply_of_ne_of_ne ij.symm kj.symm] using hh j
        · exact (n rfl).elim
    obtain ⟨h,hh⟩ := all _ ne
    exact ⟨h,fun p n v => (hh _).trans (congrArg b (e ⟨p,n,v⟩))⟩

  have only_tie (u : R → ℚ) (sz : 6 ≤ (univ.image u).card)
      {i j l n : R} (ij : i ≠ j) (ln : l ≠ n)
      (ij' : u i = u j) (ln' : u l = u n) : u i = u l := by
    by_contra bad
    have il : i ≠ l := fun h => bad (congrArg u h)
    have jl : j ≠ l := fun h => bad (ij'.trans (congrArg u h))
    have ni : n ≠ i := fun h => bad ((congrArg u h.symm).trans ln'.symm)
    let T := ((univ : Finset R).erase i).erase l
    have sub : univ.image u ⊆ T.image u := by
      intro v hv
      obtain ⟨a,_,rfl⟩ := mem_image.mp hv
      by_cases hi : a = i
      · subst a
        exact mem_image.mpr ⟨j,mem_erase.mpr ⟨jl,mem_erase.mpr ⟨ij.symm,mem_univ _⟩⟩,ij'.symm⟩
      by_cases hl : a = l
      · subst a
        exact mem_image.mpr ⟨n,mem_erase.mpr ⟨ln.symm,mem_erase.mpr ⟨ni,mem_univ _⟩⟩,ln'.symm⟩
      exact mem_image.mpr ⟨a,mem_erase.mpr ⟨hl,mem_erase.mpr ⟨hi,mem_univ _⟩⟩,rfl⟩
    have small := sz.trans ((card_le_card sub).trans card_image_le)
    unfold T at small
    rw [card_erase_of_mem (mem_erase.mpr ⟨il.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at small
    omega

  have pair_hit {P : Fam} {a b : K → R} (all : completeExcept P a b) (i j k l : K)
      (_ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (jl : j ≠ l) :
      ∃ h, P h (a i) = b j ∧ P h (a k) = b l := by
    let f := fun t : Bool => if t then i else k
    let g := fun t : Bool => if t then j else l
    have fi : Injective f := by
      intro s t h
      cases s <;> cases t
      · rfl
      · exact (ik h.symm).elim
      · exact (ik h).elim
      · rfl
    have gi : Injective g := by
      intro s t h
      cases s <;> cases t
      · rfl
      · exact (jl h.symm).elim
      · exact (jl h).elim
      · rfl
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g fi gi
    have e : σ i = j := hσ true
    have q : σ k = l := hσ false
    have ne : σ ≠ Equiv.refl K := fun z => kl (by rw [z] at q; exact q)
    obtain ⟨h,v⟩ := all _ ne
    exact ⟨h,(v i).trans (congrArg b e),(v k).trans (congrArg b q)⟩

  have offdiag {a b : K → R} {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) (ai : Injective a) (bi : Injective b)
      (all : completeExcept P a b) {i j k l : K}
      (ij : i ≠ j) (kl : k ≠ l)
      (e : cell X Y a b (i,j) = cell X Y a b (k,l)) : i = k ∧ j = l := by
    unfold cell at e
    dsimp only at e
    by_cases ik : i = k
    · subst k
      exact ⟨rfl,bi (m.2.2.2.1 (add_left_cancel e))⟩
    have jl : j ≠ l := by
      intro z
      subst l
      exact ik (ai (m.2.2.1 (add_right_cancel e)))
    obtain ⟨h,u,v⟩ := pair_hit all i j k l ij kl ik jl
    obtain ⟨g,r,s⟩ := pair_hit all j i l k ij.symm kl.symm jl ik
    have f := constant m ai bi all i k
    have d := constant m ai bi all j l
    unfold cell at f d
    dsimp only at f d
    have rev : X (a j) + Y (b i) = X (a l) + Y (b k) := by linarith only [e,f,d]
    let U := fun x => X x + Y x
    have eq (t : H) (z : K) : U (S t (a z)) = X (a z) + Y (P t (a z)) := (m.1 t _).symm
    have one : U (S h (a i)) = U (S h (a k)) := by rw [eq,eq,u,v,e]
    have two : U (S g (a j)) = U (S g (a l)) := by rw [eq,eq,r,s,rev]
    have diff := only_tie U m.2.2.2.2.2.2.2.1 ((S h).injective.ne (ai.ne ik))
      ((S g).injective.ne (ai.ne jl)) one two
    rw [eq,eq,u,r] at diff
    have base := constant m ai bi all i j
    unfold cell at base
    dsimp only at base
    exact (ij (ai (m.2.2.1 (by linarith only [base,diff])))).elim

  have normalise (P : H → Equiv.Perm R)
      (T : Finset R) (three : T.card = 3) (st : ∀ h i, P h i ∈ T ↔ i ∈ T)
      (five : (univ.image (fun h => fun i : T => P h i)).card = 5) :
      ∃ a b : K → R, Injective a ∧ Injective b ∧ (∀ i, a i ∈ T) ∧
        (∀ i, b i ∈ T) ∧ completeExcept P a b := by
    let e : K ≃ ↥T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,three])).symm
    let p := fun h => (e.trans ((P h).subtypePerm (st h))).trans e.symm
    let F := fun σ : Equiv.Perm K => fun i : T => (e (σ (e.symm i)) : R)
    have inj : Injective F := by
      intro σ τ eq
      apply Equiv.ext
      intro i
      have ef := congrFun eq (e i)
      apply e.injective
      apply Subtype.ext
      simpa only [F,e.symm_apply_apply] using ef
    have comp : F ∘ p = fun h => fun i : T => P h i := by
      funext h i
      simp only [comp_apply,F,p,Equiv.trans_apply,e.apply_symm_apply]
      rfl
    have count : (univ.image p).card = 5 := by
      rw [← card_image_of_injective _ inj,image_image]
      rwa [comp]
    have miss : (univ \ univ.image p).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _),count,card_univ,Fintype.card_perm,Fintype.card_fin]
      decide
    obtain ⟨q,hq⟩ := card_eq_one.mp miss
    refine ⟨fun i => (e i).val, fun i => (e (q i)).val,
      Subtype.val_injective.comp e.injective,
      Subtype.val_injective.comp (e.injective.comp q.injective),
      fun i => (e i).property,fun i => (e (q i)).property,?_⟩
    intro σ ne
    have active : σ.trans q ∈ univ.image p := by
      by_contra bad
      have mem := mem_sdiff.mpr ⟨mem_univ _,bad⟩
      rw [hq,mem_singleton] at mem
      apply ne
      apply Equiv.ext
      intro i
      exact q.injective (Equiv.congr_fun mem i)
    obtain ⟨h,_,eq⟩ := mem_image.mp active
    refine ⟨h,fun i => ?_⟩
    have v := congrArg (fun u : K => (e u : R)) (Equiv.congr_fun eq i)
    simp only [p,Equiv.trans_apply,e.apply_symm_apply] at v
    exact v

  let points : Finset Grid :=
    univ.filter fun p => p.1 ≠ p.2 ∨ p = (0,0)

  have symbols {a b : K → R} {P S : Fin 6 → Equiv.Perm (Fin 7)} {X Y Z W : Fin 7 → ℚ} {c : Fin 6 → ℚ} (m : Match P S X Y Z W c) (ai : Injective a) (bi : Injective b)
      (all : completeExcept P a b) :
      Injective (fun i => X i + Y i) ∧
        univ.image (fun i => X i + Y i) = points.image (cell X Y a b) := by
    let U := fun i => X i + Y i
    let f := cell X Y a b
    have n : points.card = 7 := by decide
    have off {i j : K} (ij : i ≠ j) : f (i,j) ≠ f (0,0) := by
      intro h
      have eq := h.trans (constant m ai bi all 0 j)
      exact ij (ai (m.2.2.1 (add_right_cancel eq)))
    have fi : Set.InjOn f points := by
      rintro ⟨i,j⟩ hp ⟨k,l⟩ hq v
      rcases (mem_filter.mp hp).2 with ij|z
      · rcases (mem_filter.mp hq).2 with kl|y
        · obtain ⟨e,t⟩ := offdiag m ai bi all ij kl v
          exact Prod.ext e t
        · exact (off ij (v.trans (congrArg f y))).elim
      rcases (mem_filter.mp hq).2 with kl|y
      · exact (off kl (v.symm.trans (congrArg f z))).elim
      exact z.trans y.symm
    have sub : points.image f ⊆ univ.image U := by
      intro u hu
      obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp hu
      have act : ∃ h, P h (a i) = b j := by
        rcases (mem_filter.mp hp).2 with ij|z
        · have ne : Equiv.swap i j ≠ Equiv.refl K := by
            intro t
            exact ij (by simpa only [Equiv.swap_apply_left,Equiv.refl_apply] using
              (Equiv.congr_fun t i).symm)
          obtain ⟨h,v⟩ := all _ ne
          exact ⟨h,by rw [v,Equiv.swap_apply_left]⟩
        · have ne : Equiv.swap 1 2 ≠ Equiv.refl K := by
            intro t
            have e := Equiv.congr_fun t 1
            exact (show (2:K) ≠ 1 by decide) (by simpa only [Equiv.swap_apply_left,Equiv.refl_apply] using e)
          obtain ⟨h,v⟩ := all _ ne
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
          exact ⟨h,by rw [v,Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]⟩
      obtain ⟨h,hh⟩ := act
      exact mem_image.mpr ⟨S h (a i),mem_univ _,by
        unfold U f cell
        dsimp only
        rw [← m.1 h (a i),hh]⟩
    have le := card_le_card sub
    rw [card_image_of_injOn fi,n] at le
    have up : (univ.image U).card ≤ 7 := card_image_le.trans (by rw [card_univ,Fintype.card_fin])
    refine ⟨?_,(eq_of_subset_of_card_le sub ?_).symm⟩
    · have ii := card_image_iff.mp
        (show (univ.image U).card = (univ : Finset R).card from
          le_antisymm card_image_le ((show (univ : Finset R).card ≤ 7 by decide).trans le))
      exact fun i j e => ii (mem_univ i) (mem_univ j) e
    · rwa [card_image_of_injOn fi,n]
  rintro h1 h2 h3 h4 ⟨P,S,_,_,move,_,_,disc,links,_,_,shape,d,hits,sep⟩
  obtain ⟨X,Y,Z,W,c,m⟩ := extract P S links shape ⟨d,hits,sep⟩
  obtain ⟨k,l,P,S,X,Y,Z,W,c,ord⟩ := canonical m move disc
  have m := ord.1
  have support := (all_support X Y Z W c P S m.1 m.2.1 _
    (fun _ _ => rfl) m.2.2.2.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.2).1
  have indep := (three_trades X Y Z W P S m.1 m.2.1
    (no_trade _ c m.2.2.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.2)).1
  have repeats (h g : Lab) (ne : h ≠ g) :=
    And.intro (locked m ne).1 (And.intro (locked m ne).2.1
      (And.intro (locked m ne).2.2 (omitted_count m ne)))
  have size : (drift P 0 1).card = 7 - l := by
    rw [drift_card]
    have fix : fixed P 0 1 = univ.filter fun i : Row => i.val < l := by
      ext i
      simp only [mem_fixed,mem_filter,mem_univ,true_and,ord.2.2.2.1,Equiv.refl_apply]
      exact eq_comm.trans (ord.2.2.2.2.2.2.1 i)
    rw [fix]
    rcases ord.2.2.1 with rfl|rfl <;> decide
  rcases ord.2.1 with rfl|rfl
  · have mem : ∀ i : Row, i ∈ ({0,1} : Finset Row) ↔ i.val < 2 := by decide
    have closed (h) : P h 0 ∈ ({0,1} : Finset Row) ∧ P h 1 ∈ ({0,1} : Finset Row) :=
      ⟨(mem _).mpr ((ord.2.2.2.2.2.1 h 0).mpr (by decide)),
       (mem _).mpr ((ord.2.2.2.2.2.1 h 1).mpr (by decide))⟩
    have cut := two_cut _ c m.2.2.2.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.2.2.2 P (fun _ => Equiv.refl _) Z Y
      (fun _ _ => rfl) 0 1 (by decide) closed
    rcases ord.2.2.1 with rfl|rfl
    · exact h1 ⟨P,S,X,Y,Z,W,c,m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1,m.2.2.2.2.2.1,m.2.2.2.2.2.2.1,m.2.2.2.2.2.2.2.1,m.2.2.2.2.2.2.2.2.1,m.2.2.2.2.2.2.2.2.2.1,
        m.2.2.2.2.2.2.2.2.2.2,ord.2.2.2.1,ord.2.2.2.2.1,ord.2.2.2.2.2.1,ord.2.2.2.2.2.2.1,ord.2.2.2.2.2.2.2,support,indep,repeats,
        unique_cross m (by decide) size,cut⟩
    exact h2 ⟨P,S,X,Y,Z,W,c,m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1,m.2.2.2.2.2.1,m.2.2.2.2.2.2.1,m.2.2.2.2.2.2.2.1,m.2.2.2.2.2.2.2.2.1,m.2.2.2.2.2.2.2.2.2.1,
      m.2.2.2.2.2.2.2.2.2.2,ord.2.2.2.1,ord.2.2.2.2.1,ord.2.2.2.2.2.1,ord.2.2.2.2.2.2.1,ord.2.2.2.2.2.2.2,support,indep,repeats,
      no_cross m (by decide) size,cut⟩
  let T := ({0,1,2} : Finset Row)
  have three : T.card = 3 := by decide
  have mem : ∀ i : Row, i ∈ T ↔ i.val < 3 := by decide
  have st (h i) : P h i ∈ T ↔ i ∈ T := by rw [mem,mem]; exact ord.2.2.2.2.2.1 h i
  obtain ⟨big,small,cap⟩ := three_small m T three st
  have bound : (univ.image (proj P T)).card ≤ 5 := by
    have few := card_image_le (s := (univ : Finset Lab)) (f := proj P T)
    have less : (univ.image (proj P T)).card ≠ (univ : Finset Lab).card := by
      intro eq
      have all := card_image_iff.mp eq
      obtain ⟨h,g,ne,same⟩ := triple_repeat m T three st
      exact ne (all (mem_univ h) (mem_univ g) (funext fun i => same _ i.property))
    rw [card_univ,Fintype.card_fin] at few less
    omega
  rcases ord.2.2.1 with rfl|rfl
  · refine h3 ⟨P,S,X,Y,Z,W,c,m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1,m.2.2.2.2.2.1,m.2.2.2.2.2.2.1,m.2.2.2.2.2.2.2.1,m.2.2.2.2.2.2.2.2.1,m.2.2.2.2.2.2.2.2.2.1,
      m.2.2.2.2.2.2.2.2.2.2,ord.2.2.2.1,ord.2.2.2.2.1,ord.2.2.2.2.2.1,ord.2.2.2.2.2.2.1,ord.2.2.2.2.2.2.2,support,indep,repeats,
      unique_cross m (by decide) size,big,small,bound,cap,?_⟩
    intro five
    obtain ⟨a,b,ai,bi,ma,mb,full⟩ := normalise P T three st five
    exact ⟨a,b,ai,bi,ma,mb,full,constant m ai bi full,symbols m ai bi full⟩
  refine h4 ⟨P,S,X,Y,Z,W,c,m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1,m.2.2.2.2.2.1,m.2.2.2.2.2.2.1,m.2.2.2.2.2.2.2.1,m.2.2.2.2.2.2.2.2.1,m.2.2.2.2.2.2.2.2.2.1,
    m.2.2.2.2.2.2.2.2.2.2,ord.2.2.2.1,ord.2.2.2.2.1,ord.2.2.2.2.2.1,ord.2.2.2.2.2.2.1,ord.2.2.2.2.2.2.2,support,indep,repeats,
    no_cross m (by decide) size,big,small,bound,cap,?_⟩
  intro five
  obtain ⟨a,b,ai,bi,ma,mb,full⟩ := normalise P T three st five
  exact ⟨a,b,ai,bi,ma,mb,full,constant m ai bi full,symbols m ai bi full⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
