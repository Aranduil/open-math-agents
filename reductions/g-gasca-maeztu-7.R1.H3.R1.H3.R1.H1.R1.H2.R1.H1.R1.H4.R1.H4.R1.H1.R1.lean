import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-!
# Eliminating the coordinate labels for connected matchings

Original degree-seven problem by @thatoneguy006.

For the connected child also test the order of the two symbol lists
where both differences are proportional to the same anchored row
difference. This recovers the full symbol comparison when only one
direction survives after translations. A symbol pair can tie, so its
own difference cannot serve as the anchor.

Work with the 42 occurrences in the six matchings. A shared projected
value must be a target, seen on five matchings. At most one matching
can use a second cell with the same value. Hence a value accounts for
at most four more occurrences than distinct cells, with at least
42 − 4 · 6 = 18 cells in each pair of coordinates. Three components
would allow at most 2² + 2² + 3² = 17 cells.

The spare occurrences also rule out all affine relations between the
six permutation tables. Absolute mass doubles on passing from matching
weights to spare weights, while the omitted targets require equality.

One seed per graph gives dimension at most twelve after translation.
Choose independent equations between projected values until every
coincidence follows by linearity. A nonzero solution remains, so at
most eleven links suffice. The two tests quantify over permutations,
a bounded list of links, six representative cells and a sign. All
rational data in the tests are calculated by elimination. The resulting
columns encode the exact coincidence pattern of the original witness.

Separate the cases according to connectivity of the row-column graph.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
open Finset Function Module
open scoped Classical

/-- In a linear system, record all coincidences of a nonzero solution with
at most dim−1 additional equations. Each new equation cuts dimension. -/
theorem compress {D C : Type} [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
    (w : C → D →ₗ[ℚ] ℚ) (x : D) (nx : x ≠ 0)
    (d : ℕ) (V : Submodule ℚ D) (xv : x ∈ V) (bound : finrank ℚ V ≤ d) :
    ∃ B : Finset (C × C), B.card < d ∧
      (∀ e ∈ B, w e.1 x = w e.2 x) ∧
      ∀ i j, w i x = w j x ↔
        ∀ y ∈ V, (∀ e ∈ B, w e.1 y = w e.2 y) → w i y = w j y := by
  induction d generalizing V with
  | zero =>
    have pos : 0 < finrank ℚ V :=
      finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x,xv⟩,fun h => nx (congrArg Subtype.val h)⟩
    omega
  | succ n ih =>
    by_cases done : ∀ i j, w i x = w j x → ∀ y ∈ V, w i y = w j y
    · refine ⟨∅,by simp,by simp,fun i j => ⟨?_,?_⟩⟩
      · exact fun h y hy _ => done i j h y hy
      · exact fun h => h x xv (by simp)
    push Not at done
    obtain ⟨i,j,hij,y,hy,ne⟩ := done
    let U := V ⊓ LinearMap.ker (w i - w j)
    have mem (z : D) : z ∈ U ↔ z ∈ V ∧ w i z = w j z := by
      simp only [U, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    have lt : U < V := lt_of_le_not_ge inf_le_left fun le => ne ((mem _).mp (le hy)).2
    have rank := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨B,card,allB,force⟩ := ih U ((mem _).mpr ⟨xv,hij⟩) (by omega)
    refine ⟨insert (i,j) B, lt_of_le_of_lt (card_insert_le _ _) (by omega), ?_, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | h
      · exact hij
      · exact allB e h
    · intro a b
      constructor
      · intro eq z hz seed
        exact (force a b).mp eq z ((mem z).mpr ⟨hz,seed _ (mem_insert_self _ _)⟩)
          (fun e h => seed e (mem_insert_of_mem h))
      · intro f
        apply f x xv
        intro e he
        rcases mem_insert.mp he with rfl | h
        · exact hij
        · exact allB e h

theorem has_seed (R : Finset (Fin 7)) (S : Fin 6 → Equiv.Perm (Fin 7))
    (inj : Injective (fun X : Fin 7 → ℚ =>
      ((fun h i => X i - X (S h i)), fun i:R => X i))) :
    R.Nonempty := by
  by_contra ne
  have h : (fun _ : Fin 7 => (0:ℚ)) = (fun _ => 1) := by
    apply inj
    refine Prod.ext ?_ ?_
    · funext a b
      exact (sub_self (0:ℚ)).trans (sub_self 1).symm
    · funext i
      exact (ne ⟨i,i.property⟩).elim
  exact zero_ne_one (congrFun h 0)

theorem recover (R : Finset (Fin 7)) (S : Fin 6 → Equiv.Perm (Fin 7))
    (inj : Injective (fun X : Fin 7 → ℚ =>
      ((fun h i => X i - X (S h i)), fun i:R => X i)))
    (r : Fin 7) {X Y : Fin 7 → ℚ}
    (dx : ∀ h i, X i - X (S h i) = Y i - Y (S h i))
    (zero : X r = Y r) (agree : ∀ i ∈ R.erase r, X i = Y i) : X = Y := by
  apply inj
  refine Prod.ext (funext fun h => funext fun i => dx h i) ?_
  funext i
  by_cases e : i.val = r
  · exact show X i.val = Y i.val from e ▸ zero
  · exact agree i.val (mem_erase.mpr ⟨e,i.property⟩)

set_option maxHeartbeats 1600000 in
theorem closure (P S : Fin 6 → Equiv.Perm (Fin 7)) (R Q : Finset (Fin 7))
    (ri : Injective (fun X : Fin 7 → ℚ =>
      ((fun h i => X i - X (S h i)), fun i:R => X i)))
    (qi : Injective (fun W : Fin 7 → ℚ =>
      ((fun h i => W i - W (S h ((P h).symm i))), fun i:Q => W i)))
    (X Y Z W : Fin 7 → ℚ) (yn : Injective Y)
    (aa : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (bb : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)) :
    let cell := Fin 6 × Fin 7
    let u := fun t : cell => Z t.2 + Y (P t.1 t.2)
    ∃ B : Finset (cell × cell), B.card < 10 + R.card + Q.card ∧
      ∀ i j, u i = u j ↔
        ∀ A B' C D : Fin 7 → ℚ,
          (∀ h k, A k + B' (P h k) = A (S h k) + B' (S h k)) →
          (∀ h k, C k + D (P h k) = C (S h k) + D (S h k)) →
          let w := fun t : cell => C t.2 + B' (P t.1 t.2)
          (∀ e ∈ B, w e.1 = w e.2) → w i = w j := by
  let E := fun h => (P h).symm.trans (S h)
  obtain ⟨r,hr⟩ := has_seed R S ri
  obtain ⟨q,hq⟩ := has_seed Q E qi

  let cell := Fin 6 × Fin 7
  let V : Submodule ℚ (Fin 4 → Fin 7 → ℚ) := {
    carrier := {v | v 0 r = 0 ∧ v 1 0 = 0 ∧ v 2 0 = 0 ∧ v 3 q = 0 ∧
      (∀ h i, v 0 i + v 1 (P h i) = v 0 (S h i) + v 1 (S h i)) ∧
      (∀ h i, v 2 i + v 3 (P h i) = v 2 (S h i) + v 3 (S h i))}
    zero_mem' := by simp
    add_mem' := by
      rintro v w ⟨a,b,c,d,e,f⟩ ⟨i,j,k,l,m,n⟩
      simp only [Set.mem_ofPred_eq, Pi.add_apply,a,b,c,d,i,j,k,l,zero_add,true_and]
      constructor
      · intro h t
        rw [add_add_add_comm, e, m, add_add_add_comm]
      · intro h t
        rw [add_add_add_comm, f, n, add_add_add_comm]
    smul_mem' := by
      rintro t v ⟨a,b,c,d,e,f⟩
      simp only [Set.mem_ofPred_eq, Pi.smul_apply,a,b,c,d,smul_zero,true_and]
      constructor
      · intro h i
        rw [← smul_add, ← smul_add, e]
      · intro h i
        rw [← smul_add, ← smul_add, f] }
  let T := (univ : Finset (Fin 7)).erase 0
  let φ : V →ₗ[ℚ] ((T → ℚ) × (T → ℚ) × (↥(R.erase r) → ℚ) × (↥(Q.erase q) → ℚ)) := {
    toFun := fun v => (fun i => v.val 1 i, fun i => v.val 2 i,
      fun i => v.val 0 i, fun i => v.val 3 i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have φinj : Injective φ := by
    intro v w eq
    obtain ⟨a,b,c,d,e,f⟩ := v.property
    obtain ⟨i,j,k,l,m,n⟩ := w.property
    have vb : v.val 1 = w.val 1 := by
      funext t
      by_cases z : t = 0
      · rw [z,b,j]
      · exact congrFun (congrArg Prod.fst eq) ⟨t,mem_erase.mpr ⟨z,mem_univ _⟩⟩
    have vc : v.val 2 = w.val 2 := by
      funext t
      by_cases z : t = 0
      · rw [z,c,k]
      · exact congrFun (congrArg Prod.fst (congrArg Prod.snd eq)) ⟨t,mem_erase.mpr ⟨z,mem_univ _⟩⟩
    have va : v.val 0 = w.val 0 := by
      apply recover R S ri r _ (a.trans i.symm)
      · exact fun t ht => congrFun (congrArg Prod.fst (congrArg Prod.snd
          (congrArg Prod.snd eq))) ⟨t,ht⟩
      · intro h t
        have et := e h t
        rw [vb] at et
        linarith only [et,m h t]
    have vd : v.val 3 = w.val 3 := by
      apply recover Q E qi q _ (d.trans l.symm)
      · exact fun t ht => congrFun (congrArg Prod.snd (congrArg Prod.snd
          (congrArg Prod.snd eq))) ⟨t,ht⟩
      · intro h t
        have ft := f h ((P h).symm t)
        have nt := n h ((P h).symm t)
        rw [vc, Equiv.apply_symm_apply] at ft
        rw [Equiv.apply_symm_apply] at nt
        simp only [E,Equiv.trans_apply]
        linarith only [ft,nt]
    apply Subtype.ext
    funext a
    fin_cases a
    · exact va
    · exact vb
    · exact vc
    · exact vd
  have cap : finrank ℚ V ≤ 10 + R.card + Q.card := by
    have h := LinearMap.finrank_le_finrank_of_injective φinj
    simp only [finrank_prod,finrank_pi,Fintype.card_coe,T,card_erase_of_mem (mem_univ _),
      card_erase_of_mem hr,card_erase_of_mem hq,card_univ,Fintype.card_fin] at h
    have pr := card_pos.mpr (show R.Nonempty from ⟨r,hr⟩)
    have pq := card_pos.mpr (show Q.Nonempty from ⟨q,hq⟩)
    omega
  let norm := fun A B C F : Fin 7 → ℚ => ![fun i => A i - A r, fun i => B i - B 0,
    fun i => C i - C 0, fun i => F i - F q]
  have good (A B C F : Fin 7 → ℚ)
      (ab : ∀ h k, A k + B (P h k) = A (S h k) + B (S h k))
      (cd : ∀ h k, C k + F (P h k) = C (S h k) + F (S h k)) : norm A B C F ∈ V := by
    refine ⟨sub_self _,sub_self _,sub_self _,sub_self _,?_,?_⟩
    · intro h k
      change A k - A r + (B (P h k) - B 0) = A (S h k) - A r + (B (S h k) - B 0)
      linarith only [ab h k]
    · intro h k
      change C k - C 0 + (F (P h k) - F q) = C (S h k) - C 0 + (F (S h k) - F q)
      linarith only [cd h k]
  have nz : norm X Y Z W ≠ 0 := by
    intro e
    have e' : Y 1 - Y 0 = 0 := congrFun (congrFun e 1) 1
    exact one_ne_zero (yn (sub_eq_zero.mp e'))
  let w : cell → (Fin 4 → Fin 7 → ℚ) →ₗ[ℚ] ℚ := fun t => {
    toFun := fun v => v 2 t.2 + v 1 (P t.1 t.2)
    map_add' := fun _ _ => add_add_add_comm _ _ _ _
    map_smul' := by intros; simp [mul_add] }
  have eval (A B C F : Fin 7 → ℚ) (i j : cell) :
      w i (norm A B C F) = w j (norm A B C F) ↔
      C i.2 + B (P i.1 i.2) = C j.2 + B (P j.1 j.2) := by
    change C i.2 - C 0 + (B (P i.1 i.2) - B 0) =
      C j.2 - C 0 + (B (P j.1 j.2) - B 0) ↔ _
    constructor <;> intro h <;> linarith only [h]
  obtain ⟨B,card,ok,force⟩ := compress w _ nz _ V (good X Y Z W aa bb) cap
  refine ⟨B,card,fun i j => ⟨?_,?_⟩⟩
  · intro eq A B' C F ab cd _ hyp
    apply (eval A B' C F i j).mp
    apply (force i j).mp ((eval X Y Z W i j).mpr eq) _ (good A B' C F ab cd)
    exact fun e he => (eval A B' C F e.1 e.2).mpr (hyp e he)
  · intro hyp
    exact hyp X Y Z W aa bb (fun e he => (eval X Y Z W e.1 e.2).mp (ok e he))

/- Disjoint spare values force linear independence of the six incidence
tables. Cancelling the target part would force twice the original mass. -/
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

/-- Successive elimination, starting with the coordinate vectors.  The
updated list lies in the kernel and still reproduces every solution. -/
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

set_option maxHeartbeats 1500000 in
theorem finite_model (P S : Fin 6 → Equiv.Perm (Fin 7))
    (X Y Z W : Fin 7 → ℚ)
    (aa : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (bb : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (links : List ((Fin 6 × Fin 7) × (Fin 6 × Fin 7)))
    (force :
      let cell := Fin 6 × Fin 7
      let u := fun t : cell => Z t.2 + Y (P t.1 t.2)
      ∀ i j, u i = u j ↔
        ∀ A B' C D : Fin 7 → ℚ,
          (∀ h k, A k + B' (P h k) = A (S h k) + B' (S h k)) →
          (∀ h k, C k + D (P h k) = C (S h k) + D (S h k)) →
          let w := fun t : cell => C t.2 + B' (P t.1 t.2)
          (∀ e ∈ links, w e.1 = w e.2) → w i = w j) :
  let I := Fin 4 × Fin 7
  let A := Fin 6 × Fin 7
  let keys := (List.ofFn fun i : Fin 4 => List.ofFn fun j : Fin 7 => (i,j)).flatten
  let cells := (List.ofFn fun h : Fin 6 => List.ofFn fun i : Fin 7 => (h,i)).flatten
  let law := fun (j k : Fin 4) (a : A) (x : I → ℚ) =>
    x (j,a.2) + x (k,P a.1 a.2) - (x (j,S a.1 a.2) + x (k,S a.1 a.2))
  let v := fun (x : I → ℚ) (a : A) => x (2,a.2) + x (1,P a.1 a.2)
  let rows := cells.map (law 0 1) ++ cells.map (law 2 3) ++
    links.map (fun e x => v x e.1 - v x e.2)
  let unit := fun (i j : I) => if i = j then (1:ℚ) else 0
  let step := fun (Q : I → I → ℚ) (f : (I → ℚ) → ℚ) =>
    match keys.find? (fun j => decide (f (Q j) ≠ 0)) with
    | none => Q
    | some j => fun i => Q i - (f (Q i) / f (Q j)) • Q j
  let M := rows.foldl step unit
  let sig := fun (a : A) (k : I) => v (M k) a
  let b := fun k : I => ![X,Y,Z,W] k.1 k.2
  let u := fun t : A => Z t.2 + Y (P t.1 t.2)
  (∀ i j, sig i = sig j ↔ u i = u j) ∧
  ∀ t : I, b t = ∑ k, b k * M k t := by
  intro I A keys cells law v rows unit step M sig b u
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
  obtain ⟨good,recoverB⟩ := sweep keys full rows lin
  have reps : ∀ e ∈ links, u e.1 = u e.2 := by
    intro e he
    apply (force e.1 e.2).mpr
    intro _ _ _ _ _ _ _ h
    exact h e he
  have expand (t : I) : b t = ∑ k, b k * M k t := by
    have got : b = ∑ k, b k • M k := recoverB b ((sat b).mpr ⟨aa,bb,reps⟩)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun got t
  refine ⟨?_,expand⟩
  have eval (i : A) : u i = ∑ k, b k * sig i k := by
    change b (2,i.2) + b (1,P i.1 i.2) = _
    simp only [sig,v,mul_add,sum_add_distrib]
    rw [expand (2,i.2),expand (1,P i.1 i.2)]
  intro i j
  constructor
  · intro e
    rw [eval i,eval j,e]
  · intro e
    funext k
    obtain ⟨s,t,l⟩ := (sat (M k)).mp (good k)
    exact (force i j).mp e (fun r => M k (0,r)) (fun r => M k (1,r))
      (fun r => M k (2,r)) (fun r => M k (3,r)) s t l

theorem no_block_trade (L : Fin 6 → Equiv.Perm (Fin 7))
    (ind : ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
      (∀ i j, (∑ h, if L h i = j then t h else 0) = 0) → ∀ h, t h = 0) :
    ∀ F G : Finset (Fin 6), F.card = G.card →
      (∀ i j, (F.filter fun h => L h i = j).card = (G.filter fun h => L h i = j).card) → F = G := by
  intro F G size counts
  let t := fun h : Fin 6 => (if h ∈ F then (1:ℚ) else 0) - (if h ∈ G then 1 else 0)
  have total : ∑ h, t h = 0 := by
    simp only [t,sum_sub_distrib,sum_boole,filter_mem_eq_inter,univ_inter,size,sub_self]
  have part (T : Finset (Fin 6)) (i j : Fin 7) :
      (∑ h, if L h i = j then (if h ∈ T then (1:ℚ) else 0) else 0) =
        ((T.filter fun h => L h i = j).card : ℚ) := by
    rw [← sum_boole]
    have e : (∑ h, if h ∈ T then (if L h i = j then (1:ℚ) else 0) else 0) =
        ∑ h ∈ T, if L h i = j then (1:ℚ) else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [← e]
    apply sum_congr rfl
    intro h _
    by_cases c : L h i = j <;> simp [c]
  have zero : ∀ h, t h = 0 := by
    apply ind t total
    intro i j
    have distribute (h : Fin 6) : (if L h i = j then t h else 0) =
        (if L h i = j then (if h ∈ F then (1:ℚ) else 0) else 0) -
        (if L h i = j then (if h ∈ G then 1 else 0) else 0) := by
      by_cases c : L h i = j <;> simp [c,t]
    simp_rw [distribute]
    rw [sum_sub_distrib,part,part,counts,sub_self]
  ext h
  have e := zero h
  by_cases hf : h ∈ F <;> by_cases hg : h ∈ G <;> simp [t,hf,hg] at e ⊢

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

theorem free_mode (P S : Fin 6 → Equiv.Perm (Fin 7))
    (A B : Fin 7 → ℚ)
    (add : ∀ h i, A i + B (P h i) = A (S h i) + B (S h i))
    (tie : A 0 = A 1)
    (nontrivial : ∃ i, A i ≠ A 0 ∨ B i ≠ B 0) :
  let I := Fin 4 × Fin 7
  let A := Fin 6 × Fin 7
  let keys := (List.ofFn fun i : Fin 4 => List.ofFn fun j : Fin 7 => (i,j)).flatten
  let cells := (List.ofFn fun h : Fin 6 => List.ofFn fun i : Fin 7 => (h,i)).flatten
  let law := fun (j k : Fin 4) (a : A) (x : I → ℚ) =>
    x (j,a.2) + x (k,P a.1 a.2) - (x (j,S a.1 a.2) + x (k,S a.1 a.2))
  let rows := cells.map (law 0 1) ++ [fun x => x (0,0) - x (0,1)]
  let unit := fun (i j : I) => if i = j then (1:ℚ) else 0
  let step := fun (Q : I → I → ℚ) (f : (I → ℚ) → ℚ) =>
    match keys.find? (fun j => decide (f (Q j) ≠ 0)) with
    | none => Q
    | some j => fun i => Q i - (f (Q i) / f (Q j)) • Q j
  let M := rows.foldl step unit
  ∃ k i, M k (0,i) ≠ M k (0,0) ∨ M k (1,i) ≠ M k (1,0) := by
  intro I T keys cells law rows unit step M
  let p := fun t : I => (LinearMap.proj t : (I → ℚ) →ₗ[ℚ] ℚ)
  have lin (f) (hf : f ∈ rows) : ∃ F : (I → ℚ) →ₗ[ℚ] ℚ, ∀ y, f y = F y := by
    simp only [rows,List.mem_append,List.mem_map,List.mem_singleton] at hf
    rcases hf with ⟨a,_,rfl⟩ | rfl
    · exact ⟨p (0,a.2) + p (1,P a.1 a.2) - (p (0,S a.1 a.2) + p (1,S a.1 a.2)),fun y => rfl⟩
    · exact ⟨p (0,0) - p (0,1),fun y => rfl⟩
  have full : ∀ i : I, i ∈ keys := by
    rintro ⟨i,j⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
  let b := fun k : I => ![A,B,A,B] k.1 k.2
  have ok (f) (hf : f ∈ rows) : f b = 0 := by
    simp only [rows,List.mem_append,List.mem_map,List.mem_singleton] at hf
    rcases hf with ⟨a,_,rfl⟩ | rfl
    · exact sub_eq_zero.mpr (add a.1 a.2)
    · exact sub_eq_zero.mpr tie
  have got : b = ∑ k, b k • M k := (sweep keys full rows lin).2 b ok
  have expand (t : I) : b t = ∑ k, b k * M k t := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun got t
  by_contra! h
  obtain ⟨i,hi⟩ := nontrivial
  rcases hi with h0 | h1
  · apply h0
    change b (0,i) = b (0,0)
    rw [expand,expand (0,0)]
    exact sum_congr rfl fun k _ => congrArg _ (h k i).1
  · apply h1
    change b (1,i) = b (1,0)
    rw [expand,expand (1,0)]
    exact sum_congr rfl fun k _ => congrArg _ (h k i).2

theorem connected (R : Finset (Fin 7)) (S : Fin 6 → Equiv.Perm (Fin 7))
    (inj : Injective (fun X : Fin 7 → ℚ =>
      ((fun h i => X i - X (S h i)), fun i:R => X i)))
    (small : R.card ≤ 1) :
    ∀ T : Finset (Fin 7), (∀ h i, S h i ∈ T ↔ i ∈ T) → T = ∅ ∨ T = univ := by
  intro T st
  obtain ⟨r,hr⟩ := has_seed R S inj
  let f := fun i => if i ∈ T then (1:ℚ) else 0
  have fixed : f = (fun _ => f r) := by
    apply inj
    refine Prod.ext ?_ ?_
    · funext h i
      simp [f,st]
    · funext i
      have e : i.val = r := card_le_one.mp small _ i.property _ hr
      exact congrArg f e
  by_cases yes : r ∈ T
  · right
    ext i
    have e : f i = f r := congrFun fixed i
    simp [f,yes] at e
    simp [e]
  · left
    ext i
    have e : f i = f r := congrFun fixed i
    simp [f,yes] at e
    simp [e]

theorem basis_inj {I : Type} [Fintype I] (b : I → ℚ)
    (L : Fin 7 → I → ℚ) (X : Fin 7 → ℚ)
    (eval : ∀ i, X i = ∑ k, b k * L i k) (inj : Injective X) :
    Injective L := by
  intro i j h
  apply inj
  rw [eval i,eval j,h]

theorem basis_card {I : Type} [Fintype I] (b : I → ℚ)
    (L : Fin 7 → I → ℚ) (X : Fin 7 → ℚ)
    (eval : ∀ i, X i = ∑ k, b k * L i k) (sz : 6 ≤ (univ.image X).card) :
    6 ≤ (univ.image L).card := by
  let f := fun x : I → ℚ => ∑ k, b k * x k
  have eq : X = f ∘ L := funext eval
  rw [eq,← image_image] at sz
  exact sz.trans card_image_le

theorem targets {I : Type} (c : Fin 6 → ℚ) (v : Fin 6 → Fin 7 → ℚ)
    (sig : (Fin 6 × Fin 7) → I)
    (eq : ∀ i j, sig i = sig j ↔ v i.1 i.2 = v j.1 j.2)
    (cover : ∀ h j, (∃ i, v h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ v h i) ∨ ∃ a b, a ≠ b ∧ v h a = v h i ∧ v h b = v h i) →
      (∃ b, v k b = v h i) →
      ((∀ j, c j ≠ v h i) ∨ ∃ a b, a ≠ b ∧ v k a = v h i ∧ v k b = v h i) → False) :
    ∃ d : Fin 6 → Fin 6 × Fin 7,
      (∀ j, v (d j).1 (d j).2 = c j) ∧
      (∀ h j, (∃ i, sig (h,i) = sig (d j)) ↔ j ≠ h) ∧
      (∀ h k, h ≠ k → ∀ i l, sig (h,i) = sig (k,l) →
        (∃ j, sig (h,i) = sig (d j)) ∧
        ((∀ a, sig (h,a) = sig (h,i) → a = i) ∨
          (∀ a, sig (k,a) = sig (k,l) → a = l))) := by
  have hit (j : Fin 6) : ∃ p : Fin 6 × Fin 7, v p.1 p.2 = c j := by
    by_cases z : j = 0
    · obtain ⟨i,hi⟩ := (cover 1 j).mpr (by simp [z])
      exact ⟨(1,i),hi⟩
    · obtain ⟨i,hi⟩ := (cover 0 j).mpr z
      exact ⟨(0,i),hi⟩
  choose d hd using hit
  refine ⟨d,hd,?_,?_⟩
  · intro h j
    simp only [eq,hd]
    exact cover h j
  · intro h k hk i l same
    have e : v h i = v k l := (eq _ _).mp same
    have seen : ∃ b, v k b = v h i := ⟨l,e.symm⟩
    constructor
    · by_contra! no
      have miss : ∀ j, c j ≠ v h i := fun j bad => no j ((eq _ _).mpr (bad.symm.trans (hd j).symm))
      exact apart h k hk i (Or.inl miss) seen (Or.inl miss)
    · by_contra! both
      obtain ⟨⟨a,ha,ai⟩,⟨b,hb,bl⟩⟩ := both
      exact apart h k hk i (Or.inr ⟨a,i,ai,(eq _ _).mp ha,rfl⟩) seen
        (Or.inr ⟨b,l,bl,((eq _ _).mp hb).trans e.symm,e.symm⟩)

theorem check_sign {I : Type} [Fintype I] (pos : Bool)
    (b : I → ℚ) (A B : Fin 7 → ℚ) (L M : Fin 7 → I → ℚ)
    (left : ∀ i, A i = ∑ k, b k * L i k) (right : ∀ i, B i = ∑ k, b k * M i k)
    (order : ∀ i j, A i < A j → (pos = true → B i < B j) ∧ (pos = false → B j < B i))
    (i j : Fin 7) (ne : A i ≠ A j) (p : I)
    (eq : ∀ q, (L i p - L j p) * (M i q - M j q) = (M i p - M j p) * (L i q - L j q)) :
    if pos then 0 ≤ (L i p - L j p) * (M i p - M j p)
    else (L i p - L j p) * (M i p - M j p) ≤ 0 := by
  have align : (L i p - L j p) * (B i - B j) = (M i p - M j p) * (A i - A j) := by
    rw [left i,left j,right i,right j,← sum_sub_distrib,← sum_sub_distrib,mul_sum,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [← mul_sub, ← mul_sub, mul_left_comm, eq k,mul_left_comm]
  have identity :
      (L i p - L j p) * (M i p - M j p) * (A i - A j)^2 =
        (L i p - L j p)^2 * ((A i - A j) * (B i - B j)) := by
    linear_combination -(L i p - L j p) * (A i - A j) * align
  have positive := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  split
  next h =>
    have z : 0 ≤ (A i - A j) * (B i - B j) := by
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr lt.le)
          (sub_nonpos.mpr ((order i j lt).1 h).le)
      · exact mul_nonneg (sub_nonneg.mpr gt.le) (sub_nonneg.mpr ((order j i gt).1 h).le)
    have out := mul_nonneg (sq_nonneg (L i p - L j p)) z
    rw [← identity] at out
    exact nonneg_of_mul_nonneg_left out positive
  next h =>
    have neg : pos = false := Bool.eq_false_iff.mpr h
    have z : (A i - A j) * (B i - B j) ≤ 0 := by
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lt.le)
          (sub_nonneg.mpr ((order i j lt).2 neg).le)
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr gt.le)
          (sub_nonpos.mpr ((order j i gt).2 neg).le)
    have out := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (L i p - L j p)) z
    rw [← identity] at out
    exact nonpos_of_mul_nonpos_left out positive

/- Shared values are precisely targets, each seen on five matchings.
At most one matching can use more than one cell of a prescribed value,
so overcounting by occurrences costs at most four per target. -/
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

/-- Three components would have sizes 2, 2, 3 in some order, so at most
seventeen ordered pairs could appear.  Consequently two seeds suffice. -/
theorem two_seeds (S : Fin 6 → Equiv.Perm (Fin 7))
    (mv : ∀ i, ∃ h, S h i ≠ i)
    (enough : 18 ≤ (univ.image (fun p : Fin 6 × Fin 7 => (p.2,S p.1 p.2))).card) :
    ∃ R : Finset (Fin 7), R.card ≤ 2 ∧
      Injective (fun X : Fin 7 → ℚ =>
        ((fun h i => X i - X (S h i)), fun i:R => X i)) := by
  let stable := fun T : Finset (Fin 7) => ∀ h i, S h i ∈ T ↔ i ∈ T
  have lower (T : Finset (Fin 7)) (st : stable T) (ne : T.Nonempty) : 2 ≤ T.card := by
    obtain ⟨i,hi⟩ := ne
    obtain ⟨h,d⟩ := mv i
    exact one_lt_card.mpr ⟨_,(st h i).mpr hi,i,hi,d⟩
  have atom (T : Finset (Fin 7)) (st : stable T) (nt : (univ \ T).Nonempty)
      (U : Finset (Fin 7)) (su : stable U) (sub : U ⊆ T) (nu : U.Nonempty) : T ⊆ U := by
    by_contra fail
    obtain ⟨i,hi,hni⟩ := not_subset.mp fail
    let A := T \ U
    let B := univ \ T
    have sa : stable A := by
      intro h j
      simp only [A,mem_sdiff,st h j,su h j]
    have sb : stable B := by
      intro h j
      simp only [B,mem_sdiff,st h j,mem_univ]
    have bound : univ.image (fun p : Fin 6 × Fin 7 => (p.2,S p.1 p.2)) ⊆
        (U ×ˢ U) ∪ (A ×ˢ A) ∪ (B ×ˢ B) := by
      intro p hp
      obtain ⟨⟨h,j⟩,_,rfl⟩ := mem_image.mp hp
      by_cases u : j ∈ U
      · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨u,(su h j).mpr u⟩))
      by_cases v : j ∈ T
      · have a : j ∈ A := mem_sdiff.mpr ⟨v,u⟩
        exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨a,(sa h j).mpr a⟩))
      · have b : j ∈ B := mem_sdiff.mpr ⟨mem_univ _,v⟩
        exact mem_union_right _ (mem_product.mpr ⟨b,(sb h j).mpr b⟩)
    have count := (enough.trans (card_le_card bound)).trans (card_union_le _ _)
    have left := card_union_le (U ×ˢ U) (A ×ˢ A)
    rw [card_product] at count
    rw [card_product,card_product] at left
    have a := lower A sa ⟨i,mem_sdiff.mpr ⟨hi,hni⟩⟩
    have b := lower B sb nt
    have c := lower U su nu
    have ca : A.card = T.card - U.card := card_sdiff_of_subset sub
    have cb : B.card = 7 - T.card := by
      rw [show B = univ \ T from rfl,card_sdiff_of_subset (subset_univ _),
        card_univ,Fintype.card_fin]
    have cu := card_le_card sub
    have bound2 (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 3) : m * m + 6 = 5 * m := by
      interval_cases m <;> decide
    have au := bound2 A.card a (by omega)
    have bu := bound2 B.card b (by omega)
    have uu := bound2 U.card c (by omega)
    omega
  have cover : ∃ R : Finset (Fin 7), R.card ≤ 2 ∧
      ∀ U, stable U → U.Nonempty → ∃ i ∈ R, i ∈ U := by
    by_cases ex : ∃ T : Finset (Fin 7), stable T ∧ T.Nonempty ∧ (univ \ T).Nonempty
    · obtain ⟨T,st,⟨i,hi⟩,⟨j,hj⟩⟩ := ex
      let B := univ \ T
      have sb : stable B := by
        intro h k
        simp only [B,mem_sdiff,st h k,mem_univ]
      have nb : (univ \ B).Nonempty := ⟨i,by simp [B,hi]⟩
      refine ⟨{i,j},?_,?_⟩
      · exact (card_insert_le _ _).trans (by simp)
      · rintro U su ⟨k,hk⟩
        have inter (D : Finset (Fin 7)) (sd : stable D) : stable (U ∩ D) := by
          intro h t
          simp only [mem_inter,su h t,sd h t]
        by_cases v : k ∈ T
        · have r := atom T st ⟨j,hj⟩ _ (inter T st) inter_subset_right
            ⟨k,mem_inter.mpr ⟨hk,v⟩⟩
          exact ⟨i,by simp,(mem_inter.mp (r hi)).1⟩
        · have w : k ∈ B := mem_sdiff.mpr ⟨mem_univ _,v⟩
          have r := atom B sb nb _ (inter B sb) inter_subset_right
            ⟨k,mem_inter.mpr ⟨hk,w⟩⟩
          exact ⟨j,by simp,(mem_inter.mp (r hj)).1⟩
    · refine ⟨{0},by simp,fun U su nu => ⟨0,by simp,?_⟩⟩
      by_contra miss
      exact ex ⟨U,su,nu,0,mem_sdiff.mpr ⟨mem_univ _,miss⟩⟩
  obtain ⟨R,small,hit⟩ := cover
  refine ⟨R,small,?_⟩
  intro X Y same
  have diff (h i) : X i - X (S h i) = Y i - Y (S h i) :=
    congrFun (congrFun (congrArg Prod.fst same) h) i
  funext i
  let U := univ.filter fun j => X j - Y j = X i - Y i
  have su : stable U := by
    intro h j
    simp only [U,mem_filter,mem_univ,true_and]
    constructor <;> intro e <;> linarith only [e,diff h j]
  obtain ⟨j,hj,eq⟩ := hit U su ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have samej : X j = Y j := congrFun (congrArg Prod.snd same) ⟨j,hj⟩
  exact sub_eq_zero.mp (((mem_filter.mp eq).2).symm.trans (sub_eq_zero.mpr samej))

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

/-- A symbol may be repeated, so its own difference is not always
a safe normalising factor. Compare both symbol differences with the
same nonzero row difference. If both are proportional to that row,
the two evaluations recover the ties and the orientation. -/
theorem symbol_test {I : Type} [Fintype I] (pos : Bool) (b d : I → ℚ)
    (m n : Fin 7 → I → ℚ) (D : ℚ) (U V : Fin 7 → ℚ)
    (ed : D = ∑ k, b k * d k) (nz : D ≠ 0)
    (eu : ∀ i, U i = ∑ k, b k * m i k)
    (ev : ∀ i, V i = ∑ k, b k * n i k)
    (uv : ∀ i j, (U i = U j ↔ V i = V j) ∧
      (U i < U j → (pos=true → V i < V j) ∧ (pos=false → V j < V i))) :
    ∀ i j p, d p ≠ 0 →
      (∀ q, (m i p-m j p)*d q = (m i q-m j q)*d p) →
      (∀ q, (n i p-n j p)*d q = (n i q-n j q)*d p) →
      (m i p = m j p ↔ n i p = n j p) ∧
      (if pos then 0 ≤ (m i p-m j p)*(n i p-n j p)
       else (m i p-m j p)*(n i p-n j p) ≤ 0) := by
  intro i j p np pm pn
  have scale (L : Fin 7 → I → ℚ) (A : Fin 7 → ℚ)
      (e : ∀ i, A i = ∑ k, b k * L i k)
      (line : ∀ q, (L i p-L j p)*d q = (L i q-L j q)*d p) :
      (L i p-L j p)*D = (A i-A j)*d p := by
    rw [ed,e i,e j,← sum_sub_distrib,mul_sum,sum_mul]
    refine sum_congr rfl (fun k _ => ?_)
    rw [← mul_sub,mul_left_comm,line k,mul_assoc]
  have a := scale m U eu pm
  have c := scale n V ev pn
  have ea : m i p = m j p ↔ U i = U j := by
    have eq := congrArg (fun t : ℚ => t = 0) a
    simpa only [mul_eq_zero,nz,np,or_false,sub_eq_zero] using Iff.of_eq eq
  have ec : n i p = n j p ↔ V i = V j := by
    have eq := congrArg (fun t : ℚ => t = 0) c
    simpa only [mul_eq_zero,nz,np,or_false,sub_eq_zero] using Iff.of_eq eq
  refine ⟨ea.trans ((uv i j).1.trans ec.symm),?_⟩
  have product : (m i p-m j p)*(n i p-n j p)*D^2 =
      (U i-U j)*(V i-V j)*(d p)^2 := by
    rw [sq,mul_mul_mul_comm,a,c,mul_mul_mul_comm,sq]
  have posD := sq_pos_of_ne_zero nz
  split
  next h =>
    have hsign : 0 ≤ (U i-U j)*(V i-V j) := by
      rcases lt_trichotomy (U i) (U j) with lt | eq | gt
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr lt.le)
          (sub_nonpos.mpr ((uv i j).2 lt |>.1 h).le)
      · simp [eq]
      · exact mul_nonneg (sub_nonneg.mpr gt.le)
          (sub_nonneg.mpr ((uv j i).2 gt |>.1 h).le)
    exact nonneg_of_mul_nonneg_left (product.symm ▸ mul_nonneg hsign (sq_nonneg _)) posD
  next h =>
    have neg : pos = false := Bool.eq_false_iff.mpr h
    have hsign : (U i-U j)*(V i-V j) ≤ 0 := by
      rcases lt_trichotomy (U i) (U j) with lt | eq | gt
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lt.le)
          (sub_nonneg.mpr ((uv i j).2 lt |>.2 neg).le)
      · simp [eq]
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr gt.le)
          (sub_nonpos.mpr ((uv j i).2 gt |>.2 neg).le)
    exact nonpos_of_mul_nonpos_left
      (product.symm ▸ mul_nonpos_of_nonpos_of_nonneg hsign (sq_nonneg _)) posD


theorem matrices (X Y Z W : Fin 7 → ℚ) (pos : Bool)
    (M : (Fin 4 × Fin 7) → (Fin 4 × Fin 7) → ℚ)
    (expand : let b := fun k : Fin 4 × Fin 7 => ![X,Y,Z,W] k.1 k.2
      ∀ t, b t = ∑ k, b k * M k t)
    (xi : Injective X) (yi : Injective Y)
    (diff : Injective (fun i => X i - Z i))
    (xz : ∀ i j, (X i = X j ↔ Z i = Z j) ∧
      (X i < X j → (pos=true → Z i < Z j) ∧ (pos=false → Z j < Z i)))
    (yw : ∀ i j, (Y i = Y j ↔ W i = W j) ∧
      (Y i < Y j → (pos=true → W i < W j) ∧ (pos=false → W j < W i)))
    (uv : ∀ i j, (X i+Y i = X j+Y j ↔ Z i+W i = Z j+W j) ∧
      (X i+Y i < X j+Y j → (pos=true → Z i+W i < Z j+W j) ∧
        (pos=false → Z j+W j < Z i+W i)))
    (size : 6 ≤ (univ.image (fun i => X i+Y i)).card) :
  let I := Fin 4 × Fin 7
  let row := fun (n : Fin 4) (i : Fin 7) (k : I) => M k (n,i)
  let symb := fun i k => row 0 i k + row 1 i k
  let orient := fun (L N : Fin 7 → I → ℚ) =>
    ∀ i j, i ≠ j → ∀ p,
      (∀ q, (L i p-L j p)*(N i q-N j q) = (N i p-N j p)*(L i q-L j q)) →
      if pos then 0 ≤ (L i p-L j p)*(N i p-N j p) else (L i p-L j p)*(N i p-N j p) ≤ 0
  (Injective (row 0) ∧ Injective (row 1) ∧ Injective (row 2) ∧ Injective (row 3) ∧
  Injective (fun i k => row 0 i k - row 2 i k) ∧
  6 ≤ (univ.image symb).card ∧ orient (row 0) (row 2) ∧ orient (row 1) (row 3)) ∧
    (let d := fun p => row 0 0 p - row 0 1 p
     let m := symb
     let n := fun i k => row 2 i k + row 3 i k
     ∀ i j p, d p ≠ 0 →
      (∀ q, (m i p-m j p)*d q = (m i q-m j q)*d p) →
      (∀ q, (n i p-n j p)*d q = (n i q-n j q)*d p) →
      (m i p = m j p ↔ n i p = n j p) ∧
      (if pos then 0 ≤ (m i p-m j p)*(n i p-n j p)
       else (m i p-m j p)*(n i p-n j p) ≤ 0)) := by
  intro I row symb orient
  let b := fun k : I => ![X,Y,Z,W] k.1 k.2
  have xa (i) : X i = ∑ k, b k * row 0 i k := expand (0,i)
  have ya (i) : Y i = ∑ k, b k * row 1 i k := expand (1,i)
  have za (i) : Z i = ∑ k, b k * row 2 i k := expand (2,i)
  have wa (i) : W i = ∑ k, b k * row 3 i k := expand (3,i)
  have zi : Injective Z := fun i j h => xi ((xz i j).1.mpr h)
  have wi : Injective W := fun i j h => yi ((yw i j).1.mpr h)
  refine ⟨⟨basis_inj b _ X xa xi,basis_inj b _ Y ya yi,basis_inj b _ Z za zi,
    basis_inj b _ W wa wi,basis_inj b _ _ ?_ diff,basis_card b _ _ ?_ size,?_,?_⟩,?_⟩
  · intro i
    simp only [mul_sub,sum_sub_distrib,← xa,← za]
  · intro i
    simp only [symb,mul_add,sum_add_distrib,← xa,← ya]
  · exact fun i j ne => check_sign pos b X Z _ _ xa za (fun a c => (xz a c).2) i j (xi.ne ne)
  · exact fun i j ne => check_sign pos b Y W _ _ ya wa (fun a c => (yw a c).2) i j (yi.ne ne)

  · exact symbol_test pos b _ _ _ (X 0 - X 1) (fun i => X i + Y i) (fun i => Z i + W i)
      (by simp only [mul_sub,sum_sub_distrib,← xa]) (sub_ne_zero.mpr (xi.ne (by decide)))
      (by intro i; simp only [symb,mul_add,sum_add_distrib,← xa,← ya])
      (by intro i; simp only [mul_add,sum_add_distrib,← za,← wa]) uv

theorem rects {I : Type} (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (P S : Fin 6 → Equiv.Perm (Fin 7))
    (aa : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (bb : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (u : Fin 6 → Fin 7 → ℚ)
    (hh : ∀ h i, u h i = Z i + Y (P h i))
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (sig : (Fin 6 × Fin 7) → I) (d : Fin 6 → Fin 6 × Fin 7)
    (eq : ∀ i j, sig i = sig j ↔ u i.1 i.2 = u j.1 j.2)
    (hd : ∀ j, u (d j).1 (d j).2 = c j) :
  let rect := fun (L F : Fin 6 → Equiv.Perm (Fin 7)) =>
    ∀ i j, i ≠ j →
      (∀ h, L h i ∈ ({i,j} : Finset (Fin 7)) ∧ L h j ∈ ({i,j} : Finset (Fin 7))) →
      let T := univ.filter fun h => L h i = i
      2 ≤ T.card ∧ T.card ≤ 4 ∧
      ∃ r s t v : Fin 6, r ∉ T ∧ s ∉ T ∧ r ≠ s ∧ t ∈ T ∧ v ∈ T ∧ t ≠ v ∧
        (∀ h ∈ T, sig (h,F h i) = sig (d r) ∧ sig (h,F h j) = sig (d s)) ∧
        (∀ h ∉ T, sig (h,F h i) = sig (d t) ∧ sig (h,F h j) = sig (d v))
  rect P (fun _ => Equiv.refl _) ∧ rect S (fun _ => Equiv.refl _) ∧
  rect (fun h => (P h).symm.trans (S h)) (fun h => (P h).symm) := by
  intro rect
  have make (L F : Fin 6 → Equiv.Perm (Fin 7)) (a b : Fin 7 → ℚ)
      (form : ∀ h i, u h (F h i) = a i + b (L h i)) : rect L F := by
    intro i j ij closed
    obtain ⟨lo,hi,r,s,t,v,nr,ns,rs,nt,nv,tv,_,stay,flip⟩ :=
      two_cut u c cover apart L F a b form i j ij closed
    refine ⟨lo,hi,r,s,t,v,nr,ns,rs,nt,nv,tv,?_,?_⟩
    · intro h mem
      simp only [eq,hd]
      exact stay h mem
    · intro h mem
      simp only [eq,hd]
      exact flip h mem
  let idp := fun _ : Fin 6 => Equiv.refl (Fin 7)
  refine ⟨make P idp Z Y hh,?_,?_⟩
  · apply make S idp (fun i => Z i-X i) (fun i => X i+Y i)
    intro h i
    change u h i = _
    rw [hh]
    linarith only [aa h i]
  · let E := fun h => (P h).symm.trans (S h)
    apply make E (fun h => (P h).symm) (fun i => Y i-W i)
      (fun i => Z i+W i)
    intro h i
    have e := bb h ((P h).symm i)
    simp only [hh, E,Equiv.trans_apply,Equiv.apply_symm_apply] at e ⊢
    linarith only [e]

set_option maxHeartbeats 2200000 in
theorem charts (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ) (pos : Bool)
    (P S : Fin 6 → Equiv.Perm (Fin 7))
    (aa : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (bb : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (xi : Injective X) (yi : Injective Y) (ci : Injective c)
    (diff : Injective (fun i => X i - Z i))
    (xz : ∀ i j, (X i = X j ↔ Z i = Z j) ∧
      (X i < X j → (pos=true → Z i < Z j) ∧ (pos=false → Z j < Z i)))
    (yw : ∀ i j, (Y i = Y j ↔ W i = W j) ∧
      (Y i < Y j → (pos=true → W i < W j) ∧ (pos=false → W j < W i)))
    (uv : ∀ i j, (X i+Y i = X j+Y j ↔ Z i+W i = Z j+W j) ∧
      (X i+Y i < X j+Y j → (pos=true → Z i+W i < Z j+W j) ∧
        (pos=false → Z j+W j < Z i+W i)))
    (size : 6 ≤ (univ.image (fun i => X i+Y i)).card)
    (AB : ∃ A B : Fin 7 → ℚ, (∀ h i, A i + B (P h i) = A (S h i) + B (S h i)) ∧
      A 0 = A 1 ∧ ∃ i, A i ≠ A 0 ∨ B i ≠ B 0)
    (move : ∀ i, ∃ h, P h i ≠ i)
    (cover : ∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h)
    (apart :
      let u := fun h i => Z i + Y (P h i)
      ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (R Q : Finset (Fin 7))
    (ri : Injective (fun X : Fin 7 → ℚ =>
      ((fun h i => X i - X (S h i)), fun i:R => X i)))
    (qi : Injective (fun W : Fin 7 → ℚ =>
      ((fun h i => W i - W (S h ((P h).symm i))), fun i:Q => W i)))
    (cap : ℕ) (bound : 9 + R.card + Q.card ≤ cap ∨ 13 ≤ cap) :

  let E := fun h => (P h).symm.trans (S h)
  let enough := fun L : Fin 6 → Equiv.Perm (Fin 7) =>
    18 ≤ (univ.image (fun p : Fin 6 × Fin 7 => (p.2,L p.1 p.2))).card
  let separate := fun L : Fin 6 → Equiv.Perm (Fin 7) =>
    ∀ F G : Finset (Fin 6), F.card = G.card →
      (∀ i j, (F.filter fun h => L h i = j).card =
        (G.filter fun h => L h i = j).card) → F = G
  (enough P ∧ enough S ∧ enough E) ∧
  (separate P ∧ separate S ∧ separate E) ∧
  ∃ (links : List ((Fin 6 × Fin 7) × (Fin 6 × Fin 7))), links.length ≤ cap ∧
  let I := Fin 4 × Fin 7
  let A := Fin 6 × Fin 7
  let keys := (List.ofFn fun i : Fin 4 => List.ofFn fun j : Fin 7 => (i,j)).flatten
  let cells := (List.ofFn fun h : Fin 6 => List.ofFn fun i : Fin 7 => (h,i)).flatten
  let law := fun (j k : Fin 4) (a : A) (x : I → ℚ) =>
    x (j,a.2) + x (k,P a.1 a.2) - (x (j,S a.1 a.2) + x (k,S a.1 a.2))
  let v := fun (x : I → ℚ) (a : A) => x (2,a.2) + x (1,P a.1 a.2)
  let rows := cells.map (law 0 1) ++ cells.map (law 2 3) ++
    links.map (fun e x => v x e.1 - v x e.2)
  let unit := fun (i j : I) => if i = j then (1:ℚ) else 0
  let step := fun (Q : I → I → ℚ) (f : (I → ℚ) → ℚ) =>
    match keys.find? (fun j => decide (f (Q j) ≠ 0)) with
    | none => Q
    | some j => fun i => Q i - (f (Q i) / f (Q j)) • Q j
  let M := rows.foldl step unit
  let sig := fun (a : A) (k : I) => v (M k) a
  let N := (cells.map (law 0 1) ++ [fun x : I → ℚ => x (0,0) - x (0,1)]).foldl step unit
  (∃ k i, N k (0,i) ≠ N k (0,0) ∨ N k (1,i) ≠ N k (1,0)) ∧
  (∃ pos : Bool,
    let row := fun (n : Fin 4) (i : Fin 7) (k : I) => M k (n,i)
    let symb := fun i k => row 0 i k + row 1 i k
    let orient := fun (L N : Fin 7 → I → ℚ) =>
      ∀ i j, i ≠ j → ∀ p,
        (∀ q, (L i p-L j p)*(N i q-N j q) = (N i p-N j p)*(L i q-L j q)) →
        if pos then 0 ≤ (L i p-L j p)*(N i p-N j p) else (L i p-L j p)*(N i p-N j p) ≤ 0
    (Injective (row 0) ∧ Injective (row 1) ∧ Injective (row 2) ∧ Injective (row 3) ∧
    Injective (fun i k => row 0 i k - row 2 i k) ∧
    6 ≤ (univ.image symb).card ∧ orient (row 0) (row 2) ∧ orient (row 1) (row 3)) ∧
    (let d := fun p => row 0 0 p - row 0 1 p
     let m := symb
     let n := fun i k => row 2 i k + row 3 i k
     ∀ i j p, d p ≠ 0 →
      (∀ q, (m i p-m j p)*d q = (m i q-m j q)*d p) →
      (∀ q, (n i p-n j p)*d q = (n i q-n j q)*d p) →
      (m i p = m j p ↔ n i p = n j p) ∧
      (if pos then 0 ≤ (m i p-m j p)*(n i p-n j p)
       else (m i p-m j p)*(n i p-n j p) ≤ 0))) ∧
  ∃ d : Fin 6 → A,
  (∀ h j, (∃ i, sig (h,i) = sig (d j)) ↔ j ≠ h) ∧
  (∀ h k, h ≠ k → ∀ i l, sig (h,i) = sig (k,l) →
    (∃ j, sig (h,i) = sig (d j)) ∧
    ((∀ a, sig (h,a) = sig (h,i) → a = i) ∨
      (∀ a, sig (k,a) = sig (k,l) → a = l))) ∧
  let rect := fun (L F : Fin 6 → Equiv.Perm (Fin 7)) =>
    ∀ i j, i ≠ j →
      (∀ h, L h i ∈ ({i,j} : Finset (Fin 7)) ∧ L h j ∈ ({i,j} : Finset (Fin 7))) →
      let T := univ.filter fun h => L h i = i
      2 ≤ T.card ∧ T.card ≤ 4 ∧
      ∃ r s t v : Fin 6, r ∉ T ∧ s ∉ T ∧ r ≠ s ∧ t ∈ T ∧ v ∈ T ∧ t ≠ v ∧
        (∀ h ∈ T, sig (h,F h i) = sig (d r) ∧ sig (h,F h j) = sig (d s)) ∧
        (∀ h ∉ T, sig (h,F h i) = sig (d t) ∧ sig (h,F h j) = sig (d v))
  rect P (fun _ => Equiv.refl _) ∧ rect S (fun _ => Equiv.refl _) ∧
  rect (fun h => (P h).symm.trans (S h)) (fun h => (P h).symm)
 := by
  intro E enough separate
  let u := fun h i => Z i + Y (P h i)
  have all := all_support X Y Z W c P S aa bb u (fun _ _ => rfl) cover apart
  have mass := no_trade u c ci cover apart
  obtain ⟨a,b,f⟩ := three_trades X Y Z W P S aa bb mass
  refine ⟨all,⟨no_block_trade _ a,no_block_trade _ b,no_block_trade _ f⟩,?_⟩
  have small : ∃ (R' Q' : Finset (Fin 7)), 9 + R'.card + Q'.card ≤ cap ∧
      Injective (fun x : Fin 7 → ℚ => ((fun h i => x i - x (S h i)), fun i:R' => x i)) ∧
      Injective (fun w : Fin 7 → ℚ => ((fun h i => w i - w (E h i)), fun i:Q' => w i)) := by
    rcases bound with bound | bound
    · exact ⟨R,Q,bound,ri,qi⟩
    have ms (i) : ∃ h, S h i ≠ i := by
      obtain ⟨h,ne⟩ := move i
      refine ⟨h,?_⟩
      intro e
      have t := aa h i
      rw [e] at t
      exact ne (yi (add_left_cancel t))
    have me (i) : ∃ h, E h i ≠ i := by
      obtain ⟨h,ne⟩ := move i
      refine ⟨h,?_⟩
      intro eq
      change S h ((P h).symm i) = i at eq
      have t := aa h ((P h).symm i)
      rw [Equiv.apply_symm_apply,eq] at t
      have z := xi (add_right_cancel t)
      exact ne (by rw [← z,Equiv.apply_symm_apply]; exact z.symm)
    obtain ⟨r,hr,ir⟩ := two_seeds S ms all.2.1
    obtain ⟨q,hq,iq⟩ := two_seeds E me all.2.2
    exact ⟨r,q,by omega,ir,iq⟩
  obtain ⟨r,q,budget,ir,iq⟩ := small
  obtain ⟨B,count,force⟩ := closure P S r q ir iq X Y Z W yi aa bb
  refine ⟨B.toList,by rw [Finset.length_toList]; omega,?_⟩
  intro I A keys cells law v rows unit step M sig N
  have model := finite_model P S X Y Z W aa bb B.toList (by
    simp only [Finset.mem_toList]
    exact force)
  obtain ⟨same,expand⟩ := model
  obtain ⟨A₁,B₁,add,tie,nt⟩ := AB
  obtain ⟨d,hd,hit,off⟩ := targets c u sig same cover apart
  exact ⟨free_mode P S A₁ B₁ add tie nt,
    ⟨pos,matrices X Y Z W pos M expand xi yi diff xz yw uv size⟩,
    d,hit,off,rects X Y Z W c P S aa bb u (fun _ _ => rfl) cover apart sig d same hd⟩

def H1 : Prop :=
  ¬∃P S:Fin 6→Equiv.Perm (Fin 7),
  P 0=Equiv.refl _∧S 0=Equiv.refl _∧(∀i,∃h,P h i≠i)∧
  let single:=fun L:Fin 6→Equiv.Perm (Fin 7) =>
    ∀T:Finset (Fin 7),(∀h i,L h i∈T↔i∈T)→T=∅∨T=univ
  single S∧single (fun h=>(P h).symm.trans (S h))∧single P∧
  let I:=Fin 4×Fin 7
  let A:=Fin 6×Fin 7
  ∃L:List (A×A),L.length≤11∧
  let e:=fun n=>(List.ofFn fun i:Fin n=>List.ofFn fun j:Fin 7=>(i,j)).flatten
  let K:=e 4
  let C:=e 6
  let law:=fun (j k:Fin 4) (a:A) (x:I→ℚ) =>
    x (j,a.2)+x (k,P a.1 a.2)-(x (j,S a.1 a.2)+x (k,S a.1 a.2))
  let v:=fun (x:I→ℚ) (a:A)=>x (2,a.2)+x (1,P a.1 a.2)
  let rows:=C.map (law 0 1)++C.map (law 2 3)++
    L.map (fun e x=>v x e.1-v x e.2)
  let b:=fun (i j:I)=>if i=j then (1:ℚ) else 0
  let f:=fun (Q:I→I→ℚ) (f:(I→ℚ)→ℚ) =>
    match K.find? (fun j=>decide (f (Q j)≠0)) with
    | none=>Q
    | some j=>fun i=>Q i-(f (Q i)/f (Q j))•Q j
  let M:=rows.foldl f b
  let g:=fun (a:A) (k:I)=>v (M k) a
  let N:=(C.map (law 0 1)++[fun x:I→ℚ=>x (0,0)-x (0,1)]).foldl f b
  (∃k i,N k (0,i)≠N k (0,0)∨N k (1,i)≠N k (1,0))∧
  (∃pos:Bool,
    let x:=fun (n:Fin 4) (i:Fin 7) (k:I)=>M k (n,i)
    let m:=fun i k=>x 0 i k+x 1 i k
    let r:=fun (p:I) (a b:I→ℚ)=>∀q,a p*b q=b p*a q
    let t:=fun (x y:ℚ)=>if pos then 0≤x*y else x*y≤0
    let o:=fun (L N:Fin 7→I→ℚ)=>∀i j,i≠j→∀p,
      let a:=L i-L j
      let b:=N i-N j
      r p a b→t (a p) (b p)
    (Injective (x 0)∧Injective (x 1)∧Injective (x 2)∧Injective (x 3)∧
    Injective (fun i k=>x 0 i k-x 2 i k)∧
    6≤(univ.image m).card∧o (x 0) (x 2)∧o (x 1) (x 3))∧
    (let d:=x 0 0-x 0 1
     let n:=fun i k=>x 2 i k+x 3 i k
     ∀i j p,d p≠0→
      let a:=m i-m j
      let b:=n i-n j
      (∀q,a p*d q=a q*d p)→(∀q,b p*d q=b q*d p)→
      (m i p=m j p↔n i p=n j p)∧t (a p) (b p)))∧
  ∃d:Fin 6→A,
  (∀h j,(∃i,g (h,i)=g (d j))↔j≠h)∧
  (∀h k,h≠k→∀i l,g (h,i)=g (k,l)→
    (∃j,g (h,i)=g (d j))∧
    ((∀a,g (h,a)=g (h,i)→a=i)∨
      (∀a,g (k,a)=g (k,l)→a=l)))

def H2 : Prop :=
  ¬∃ P S : Fin 6→Equiv.Perm (Fin 7),
  P 0=Equiv.refl _∧S 0=Equiv.refl _∧(∀ i,∃ h,P h i≠i)∧
  let single := fun L : Fin 6→Equiv.Perm (Fin 7) =>
    ∀ T : Finset (Fin 7),(∀ h i,L h i ∈ T↔i ∈ T)→T=∅∨T=univ
  single S∧single (fun h => (P h).symm.trans (S h))∧(¬single P)∧
  ∃ links : List ((Fin 6×Fin 7)×(Fin 6×Fin 7)),links.length≤11∧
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
  let N := (C.map (law 0 1)++[fun x : I→ℚ => x (0,0)-x (0,1)]).foldl step unit
  (∃ k i,N k (0,i)≠N k (0,0)∨N k (1,i)≠N k (1,0))∧
  (∃ pos : Bool,
    let x := fun (n : Fin 4) (i : Fin 7) (k : I) => M k (n,i)
    let m := fun i k => x 0 i k+x 1 i k
    let o := fun (L N : Fin 7→I→ℚ) =>
      ∀ i j,i≠j→∀ p,
        (∀ q,(L i p-L j p)*(N i q-N j q)=(N i p-N j p)*(L i q-L j q))→
        if pos then 0≤(L i p-L j p)*(N i p-N j p) else (L i p-L j p)*(N i p-N j p)≤0
    Injective (x 0)∧Injective (x 1)∧Injective (x 2)∧Injective (x 3)∧
    Injective (fun i k => x 0 i k-x 2 i k)∧
    6≤(univ.image m).card∧o (x 0) (x 2)∧o (x 1) (x 3))∧
  ∃ d : Fin 6→A,
  (∀ h j,(∃ i,g (h,i)=g (d j))↔j≠h)∧
  (∀ h k,h≠k→∀ i l,g (h,i)=g (k,l)→
    (∃ j,g (h,i)=g (d j))∧
    ((∀ a,g (h,a)=g (h,i)→a=i)∨
      (∀ a,g (k,a)=g (k,l)→a=l)))

set_option maxHeartbeats 2300000 in
theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  rintro h₁ h₂ ⟨y,z,R,Q,x,w,pc,P,S,pos,net⟩
  let Y := fun i => ((y i).val:ℚ)
  let Z := fun i => ((z i).val:ℚ)
  let E := fun h => (P h).symm.trans (S h)
  let dx := fun X:Fin 7 → ℚ => ((fun h i => X i - X (S h i)), fun i:R => X i)
  let dw := fun W:Fin 7 → ℚ => ((fun h i => W i - W (E h i)), fun i:Q => W i)
  let bx := ((fun h i => Y (S h i) - Y (P h i)), fun i:R => ((x i).val:ℚ))
  let bw := ((fun h i => Z (E h i) - Z ((P h).symm i)), fun i:Q => ((w i).val:ℚ))
  let X := invFun dx bx
  let W := invFun dw bw
  let c := fun j => Z (pc j).1 + Y (pc j).2
  obtain ⟨sr,sq,ri,qi,ex,ew,rest⟩ := net
  obtain ⟨free,xi,yi,ci,diff,xz,yw,uv,p₀,s₀,sz,cover,move,apart⟩ := rest
  have add (h i) : X i + Y (P h i) = X (S h i) + Y (S h i) := by
    have e : X i - X (S h i) = Y (S h i) - Y (P h i) :=
      congrFun (congrFun (congrArg Prod.fst ex) h) i
    linarith only [e]
  have dual (h i) : Z i + W (P h i) = Z (S h i) + W (S h i) := by
    have e : W (P h i) - W (E h (P h i)) = Z (E h (P h i)) - Z ((P h).symm (P h i)) :=
      congrFun (congrFun (congrArg Prod.fst ew) h) (P h i)
    simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply] at e
    linarith only [e]
  have mode : ∃ A B : Fin 7 → ℚ, (∀ h i, A i + B (P h i) = A (S h i) + B (S h i)) ∧
      A 0 = A 1 ∧ ∃ i, A i ≠ A 0 ∨ B i ≠ B 0 := by
    by_contra notMode
    apply free
    intro a b A B rel tie i
    have fixed : A i = A 0 ∧ B i = B 0 := by
      by_contra! ne
      refine notMode ⟨A,B,rel.1,?_,i,?_⟩
      · simp only [A,tie]
      · by_cases eq : A i = A 0
        · exact Or.inr (ne eq)
        · exact Or.inl eq
    obtain ⟨p,q⟩ := fixed
    dsimp only [A,B] at p q
    exact ⟨Fin.ext (by exact_mod_cast p),Fin.ext (by exact_mod_cast q)⟩
  have ready := charts X Y Z W c pos P S add dual xi yi ci diff xz yw uv sz mode move cover
    (fun h k ne i e b f => apart h k ne i ⟨⟨i,rfl⟩,e⟩ ⟨b,f⟩) R Q ri qi 11 (Or.inl (by omega))
  obtain ⟨_,_,links,hlinks,rest₂⟩ := ready
  obtain ⟨mode₂,shape,d,hits,sep,_⟩ := rest₂
  have first := connected R S ri sr
  have second := connected Q E qi sq
  by_cases together : ∀ T : Finset (Fin 7), (∀ h i, P h i ∈ T ↔ i ∈ T) → T = ∅ ∨ T = univ
  · exact h₁ ⟨P,S,p₀,s₀,move,first,second,together,links,hlinks,mode₂,shape,d,hits,sep⟩
  · obtain ⟨p,parts⟩ := shape
    exact h₂ ⟨P,S,p₀,s₀,move,first,second,together,links,hlinks,mode₂,⟨p,parts.1⟩,d,hits,sep⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
