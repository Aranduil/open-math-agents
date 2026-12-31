import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
# Split H4 (E-stable 3-cut) into ties and three `max_g` strata

Normalize the 3-cut into an ordered `Deck 4` on `Fin 7` (rows `R`, columns `C`, sums `U`),
retaining the dual chart `(X, Y, Z, W, c)` and incidence conditions, and partition into:
- `H1`: tie among `U 0, U 1, U 2, U 3` (covered by the three small tie graphs `Tie0..2`),
- `H2`: strictly increasing `U` on `0..3` with every 4-subset `P h {0..3}` at rank `≤ 20`,
- `H3`: strictly increasing `U` on `0..3` with maximum 4-subset rank in `{21, 22, 23}`,
- `H4`: strictly increasing `U` on `0..3` with maximum 4-subset rank `≥ 24`.
Original degree-seven problem by @thatoneguy006.
-/

section
namespace J
open Finset Function Module
open scoped Classical


/- In a linear system, record all coincidences of a nonzero solution with
at most dim−1 additional equations. Each new equation cuts dimension. -/
private theorem compress {D C : Type} [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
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


private theorem has_seed (R : Finset (Fin 7)) (S : Fin 6 → Equiv.Perm (Fin 7))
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

private theorem recover (R : Finset (Fin 7)) (S : Fin 6 → Equiv.Perm (Fin 7))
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
private theorem closure (P S : Fin 6 → Equiv.Perm (Fin 7)) (R Q : Finset (Fin 7))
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
private theorem no_trade (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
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


private theorem grid_trade (L : Fin 6 → Equiv.Perm (Fin 7)) (f : Fin 7 → Fin 7 → ℚ)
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

private theorem three_trades (X Y Z W : Fin 7 → ℚ)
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
end

section
namespace J
open Finset Function Module
open scoped Classical


private theorem forced_pair (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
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

private theorem two_cut (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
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
end

section
namespace J
open Finset Function Module
open scoped Classical


/- Shared values are precisely targets, each seen on five matchings.
At most one matching can use more than one cell of a prescribed value,
so overcounting by occurrences costs at most four per target. -/
set_option maxHeartbeats 1500000 in
private theorem support_lb (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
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


private theorem all_support (X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ)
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


end J
end

section
namespace J
open Finset Function Module
open scoped Classical


/- In a three-element grid with fixed rows and prescribed symbols, two
different matchings on a common column set must use the same cyclic
translates. In particular, at most one column set admits two matchings. -/
set_option maxHeartbeats 900000 in
private theorem triple_shape (x y z a b c u v w d : ℚ)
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

private theorem three_perm {α : Type} (x y z : α) (r s t : α)
    (rs : r ≠ s) (st : s ≠ t) (tr : t ≠ r)
    (ir : r = x ∨ r = y ∨ r = z) (is' : s = x ∨ s = y ∨ s = z)
    (it : t = x ∨ t = y ∨ t = z) :
    (r=x ∧ s=y ∧ t=z) ∨ (r=x ∧ s=z ∧ t=y) ∨ (r=y ∧ s=x ∧ t=z) ∨
    (r=y ∧ s=z ∧ t=x) ∨ (r=z ∧ s=x ∧ t=y) ∨ (r=z ∧ s=y ∧ t=x) := by
  grind only

private theorem cycle_anchor (S : Fin 6 → Equiv.Perm (Fin 7)) (id : S 0 = Equiv.refl _)
    (mv : ∀ i, ∃ h, S h i ≠ i)
    (i j k : Fin 7) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (st : ∀ h l, S h l ∈ ({i,j,k} : Finset (Fin 7)) ↔ l ∈ ({i,j,k} : Finset (Fin 7))) :
    ∃ h g, S h i ≠ S g i ∧ S h j ≠ S g j ∧ S h k ≠ S g k := by
  have p (h) (l) (hl : l ∈ ({i,j,k} : Finset (Fin 7))) :
      S h l = i ∨ S h l = j ∨ S h l = k := by
    simpa only [mem_insert,mem_singleton] using (st h l).mpr hl
  have perm (h) := three_perm i j k _ _ _ ((S h).injective.ne ij) ((S h).injective.ne jk)
    ((S h).injective.ne ki) (p h i (by simp)) (p h j (by simp)) (p h k (by simp))
  by_contra! bad
  have base (h) : S h i = i ∨ S h j = j ∨ S h k = k := by
    have a := bad h 0
    rw [id] at a
    change S h i ≠ i → S h j ≠ j → S h k = k at a
    exact or_iff_not_imp_left.mpr fun b => or_iff_not_imp_left.mpr (a b)
  obtain ⟨a,ha⟩ := mv i
  obtain ⟨b,hb⟩ := mv j
  obtain ⟨c,hc⟩ := mv k
  have p1 := perm a
  have p2 := perm b
  have p3 := perm c
  have b1 := base a
  have b2 := base b
  have b3 := base c
  have ab := bad a b
  have ac := bad a c
  have bc := bad b c
  grind only

/- A four-position complement determines the cyclic order of the remaining
three labels, up to the two possible orientations. -/
set_option maxHeartbeats 1400000 in
private theorem same_complement (P S : Fin 6 → Equiv.Perm (Fin 7))
    (X Y : Fin 7 → ℚ) (xi : Injective X) (yi : Injective Y) (inj : Injective P)
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (i j k : Fin 7) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (st : ∀ h l, S h l ∈ ({i,j,k} : Finset (Fin 7)) ↔ l ∈ ({i,j,k} : Finset (Fin 7)))
    (g h : Fin 6) (gh : g ≠ h)
    (same : ∀ l, l ∉ ({i,j,k} : Finset (Fin 7)) → P g l = P h l) :
    let d := (Y i+Y j+Y k-(X i+X j+X k))/3
    let plus := fun f => Y (P f i) = X j+d ∧ Y (P f j) = X k+d ∧ Y (P f k) = X i+d
    let minus := fun f => Y (P f i) = X k+d ∧ Y (P f j) = X i+d ∧ Y (P f k) = X j+d
    (plus g ∧ minus h) ∨ (minus g ∧ plus h) := by
  intro d plus minus
  let T : Finset (Fin 7) := {i,j,k}
  have im (f : Fin 6) : T.image (S f) = T := by
    ext l
    constructor
    · intro ht
      obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
      exact (st f m).mpr hm
    · intro hl
      exact mem_image.mpr ⟨(S f).symm l,(st f _).mp (by rwa [Equiv.apply_symm_apply]),
        (S f).apply_symm_apply l⟩
  have sum (f : Fin 6) (F : ℚ → ℚ) :
      F (X i + Y (P f i)) + F (X j + Y (P f j)) + F (X k + Y (P f k)) =
      F (X i + Y i) + F (X j + Y j) + F (X k + Y k) := by
    let a := fun m => F (X m + Y m)
    have e := sum_image (f := a) (show Set.InjOn (S f) ↑T from (S f).injective.injOn)
    rw [im] at e
    simp only [T,sum_insert (show i ∉ ({j,k} : Finset (Fin 7)) by simp [ij,ki.symm]),
      sum_pair jk,a] at e
    simp only [add,add_assoc]
    exact e.symm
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
    have ht : S h l ∈ T.image (S g) := by rw [im]; exact (st h l).mpr hl
    obtain ⟨m,hm,e⟩ := mem_image.mp ht
    simp only [T,mem_insert,mem_singleton] at hm
    simp only [add,← e]
    rcases hm with a|a|a <;> simp [a]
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
  have s := sum g (fun t => t)
  have shift : Y (P g i) + Y (P g j) + Y (P g k) = X i + X j + X k + 3*d := by
    dsimp only [d]
    linarith only [s]
  have moment := (sum g (fun x => x^2)).trans (sum h (fun x => x^2)).symm
  have pg : Injective (fun x => Y (P g x)) := yi.comp (P g).injective
  have ph : Injective (fun x => Y (P h x)) := yi.comp (P h).injective
  exact triple_shape _ _ _ _ _ _ _ _ _ d (xi.ne ij) (xi.ne jk) (xi.ne ki)
    (pg.ne ij) (pg.ne jk) (pg.ne ki) (ph.ne ij) (ph.ne jk) (ph.ne ki)
    (rel i (by simp [T])) (rel j (by simp [T])) (rel k (by simp [T])) ne
    (sr i (by simp [T])) (sr j (by simp [T])) (sr k (by simp [T])) moment shift

/- A four-term trade would give a nonzero affine relation. -/
private theorem no_rectangle (P : Fin 6 → Equiv.Perm (Fin 7))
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

set_option maxHeartbeats 1400000 in
private theorem five_large (P S : Fin 6 → Equiv.Perm (Fin 7))
    (X Y : Fin 7 → ℚ) (xi : Injective X) (yi : Injective Y) (inj : Injective P)
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (i j k : Fin 7) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (st : ∀ h l, S h l ∈ ({i,j,k} : Finset (Fin 7)) ↔ l ∈ ({i,j,k} : Finset (Fin 7)))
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
    same_complement P S X Y xi yi inj add i j k ij jk ki st p q ne (outside same)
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
end J
end

section
namespace J
open Finset Function Module
open scoped Classical


/- A four-position complement determines the cyclic order of the remaining
three labels, up to the two possible orientations. -/
set_option maxHeartbeats 1400000 in
private theorem cut_total {T : Finset (Fin 7)} {p : Equiv.Perm (Fin 7)} (Y : Fin 7 → ℚ)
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

private theorem stable_sum {T : Finset (Fin 7)} {p s : Equiv.Perm (Fin 7)}
    (X Y : Fin 7 → ℚ) (add : ∀ l, X l + Y (p l) = X (s l) + Y (s l))
    (st : (∀ l, p l ∈ T ↔ l ∈ T) ∨ (∀ l, s l ∈ T ↔ l ∈ T)) :
    (∑ l ∈ T, Y (p l)) = ∑ l ∈ T, Y l := by
  rcases st with st|st
  · exact cut_total Y st
  · have a := cut_total (fun l => X l + Y l) st
    simp only [←add,sum_add_distrib,add_right_inj] at a
    exact a

end J
end

section
namespace J
open Finset Function
open scoped Classical

private structure Match (P S : Fin 6 → Equiv.Perm (Fin 7)) (X Y Z W : Fin 7 → ℚ)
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

private theorem avoid {I : Type} (s : Finset (I → ℚ)) :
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

private theorem rational_projection {I : Type} (s : Finset (I → ℚ)) :
    ∃ f : (I → ℚ) →ₗ[ℚ] ℚ, Set.InjOn f ↑s := by
  obtain ⟨f,hf⟩ := avoid ((s ×ˢ s).image (fun z => z.1 - z.2))
  refine ⟨f,?_⟩
  intro x hx y hy hxy
  by_contra ne
  exact hf (x-y) (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
    (sub_ne_zero.mpr ne) (by rw [map_sub,hxy,sub_self])

end J
end

section
namespace J.Projection
open Function
open scoped Classical

private abbrev H := Fin 6
private abbrev I := Fin 7
private abbrev Tab (D : Type) := H → I → D

variable {D : Type} {u : Tab D} {e : D → ℚ} {c : H → ℚ}

private structure Fits (u : Tab D) (e : D → ℚ) (c : H → ℚ) : Prop where
  cover : ∀ h j, (∃ i, e (u h i) = c j) ↔ j ≠ h
  apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ e (u h i)) ∨
        ∃ a b, a ≠ b ∧ e (u h a) = e (u h i) ∧ e (u h b) = e (u h i)) →
      (∃ b, e (u k b) = e (u h i)) →
      ((∀ j, c j ≠ e (u h i)) ∨
        ∃ a b, a ≠ b ∧ e (u k a) = e (u h i) ∧ e (u k b) = e (u h i)) → False

private def hit (u : Tab D) (x : D) (h : H) : Prop := ∃ i, u h i = x
private def twice (u : Tab D) (x : D) (h : H) : Prop :=
  ∃ i j, i ≠ j ∧ u h i = x ∧ u h j = x
private def shared (u : Tab D) (x : D) : Prop :=
  ∃ h k, h ≠ k ∧ hit u x h ∧ hit u x k
private def exactMask (u : Tab D) (x : D) (a : H) : Prop :=
  ∀ h, hit u x h ↔ a ≠ h
private def single (u : Tab D) (x : D) (a : H) : Prop :=
  ∀ h, hit u x h ↔ a = h
private def repeatMask (u : Tab D) (x y : D) (h : H) : Prop :=
  twice u x h ∨ twice u y h ∨ hit u x h ∧ hit u y h
private def okMerge (u : Tab D) (x y : D) : Prop :=
  (∃ h, ¬hit u x h ∧ ¬hit u y h) ∧
  ∀ h k, repeatMask u x y h → repeatMask u x y k → h = k

private theorem target (m : Fits u e c) {x : D} (hs : shared u x) : ∃ a, e x = c a := by
  obtain ⟨h,k,hk,⟨i,hi⟩,⟨j,hj⟩⟩ := hs
  by_contra! n
  have out : ∀ a, c a ≠ e (u h i) := fun a => by rw [hi]; exact (n a).symm
  exact m.apart h k hk i (.inl out) ⟨j,by rw [hi,hj]⟩ (.inl out)

private theorem missing (m : Fits u e c) {x : D} {a : H} (ha : e x = c a) : ¬hit u x a := by
  rintro ⟨i,hi⟩
  exact (m.cover a a).mp ⟨i, by rw [hi,ha]⟩ rfl

private theorem no_full (m : Fits u e c) (x : D) (hs : ∀ h, hit u x h) : False := by
  obtain ⟨a,ha⟩ := target m (x:=x) ⟨0,1,by decide,hs _,hs _⟩
  exact missing m ha (hs _)

private theorem twice_unique (m : Fits u e c) {x : ℚ} (h k : H)
    (lh : ∃ i j, i ≠ j ∧ e (u h i) = x ∧ e (u h j) = x)
    (lk : ∃ i j, i ≠ j ∧ e (u k i) = x ∧ e (u k j) = x) : h = k := by
  obtain ⟨i,j,ij,hi,hj⟩ := lh
  obtain ⟨a,b,ab,ka,kb⟩ := lk
  by_contra hk
  exact m.apart h k hk i (.inr ⟨i,j,ij,rfl,hj.trans hi.symm⟩)
    ⟨a,ka.trans hi.symm⟩ (.inr ⟨a,b,ab,ka.trans hi.symm,kb.trans hi.symm⟩)

private theorem merge_ok (m : Fits u e c) {x y : D} (ne : x ≠ y) (eq : e x = e y) :
    okMerge u x y := by
  constructor
  · by_cases h : ∃ a, e x = c a
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,missing m ha,missing m (eq.symm.trans ha)⟩
    · push Not at h
      have one : ∀ a, hit u x a ∨ hit u y a → ∃ i, e (u a i) = e x := by
        rintro a (⟨i,hi⟩|⟨i,hi⟩)
        · exact ⟨i,by rw [hi]⟩
        · exact ⟨i,by rw [hi,eq]⟩
      by_contra! bad
      have all (a : H) : hit u x a ∨ hit u y a := by
        by_cases hx : hit u x a
        · exact .inl hx
        · exact .inr (bad a hx)
      obtain ⟨i,hi⟩ := one 0 (all 0)
      obtain ⟨j,hj⟩ := one 1 (all 1)
      have out : ∀ a, c a ≠ e (u 0 i) := fun a => by rw [hi]; exact (h a).symm
      exact m.apart 0 1 (by decide) i (.inl out) ⟨j,hj.trans hi.symm⟩ (.inl out)
  · have rep (h) (r : repeatMask u x y h) :
        ∃ i j, i ≠ j ∧ e (u h i) = e x ∧ e (u h j) = e x := by
      rcases r with ⟨i,j,ij,hi,hj⟩|⟨i,j,ij,hi,hj⟩|⟨⟨i,hi⟩,⟨j,hj⟩⟩
      · exact ⟨i,j,ij,by rw [hi],by rw [hj]⟩
      · exact ⟨i,j,ij,by rw [hi,eq],by rw [hj,eq]⟩
      · exact ⟨i,j,by rintro rfl; exact ne (hi.symm.trans hj),by rw [hi],by rw [hj,eq]⟩
    exact fun h k hh hk => twice_unique m h k (rep h hh) (rep k hk)

private theorem forced (m : Fits u e c) {x : D} {a : H} (hx : exactMask u x a) :
    e x = c a := by
  have two : ∀ a : H, ∃ h k : H, h ≠ k ∧ a ≠ h ∧ a ≠ k := by decide
  obtain ⟨h,k,hk,ah,ak⟩ := two a
  obtain ⟨b,hb⟩ := target m (x:=x) ⟨h,k,hk,(hx h).mpr ah,(hx k).mpr ak⟩
  have ab : a = b := by_contra fun n => missing m hb ((hx b).mpr n)
  rw [ab,hb]

private theorem pair_forced (m : Fits u e c) {x y : D} {a : H}
    (hx : exactMask u x a) (hy : exactMask u y a) : e x = e y :=
  (forced m hx).trans (forced m hy).symm

private theorem grow (m : Fits u e c) {x : D} (hs : shared u x)
    (p q : H) (pq : p ≠ q) (hp : ¬hit u x p) (hq : ¬hit u x q) :
    ∃ y, (hit u y p ∨ hit u y q) ∧ x ≠ y ∧ okMerge u x y ∧ e x = e y := by
  obtain ⟨a,ha⟩ := target m hs
  have one : ∃ h, (h = p ∨ h = q) ∧ a ≠ h := by
    by_cases ap : a = p
    · exact ⟨q,.inr rfl,ap.symm ▸ pq⟩
    · exact ⟨p,.inl rfl,ap⟩
  obtain ⟨h,hh,ah⟩ := one
  obtain ⟨i,hi⟩ := (m.cover h a).mpr ah
  have ne : x ≠ u h i := by
    rintro rfl
    rcases hh with rfl|rfl
    · exact hp ⟨i,rfl⟩
    · exact hq ⟨i,rfl⟩
  refine ⟨u h i,?_,ne,merge_ok m ne (ha.trans hi.symm),ha.trans hi.symm⟩
  rcases hh with rfl|rfl
  · exact .inl ⟨i,rfl⟩
  · exact .inr ⟨i,rfl⟩

private theorem new_target (m : Fits u e c)
    (complete : ∀ x, shared u x → ∃ a, exactMask u x a)
    (a : H) (absent : ∀ x, ¬exactMask u x a)
    (p q : H) (pq : p ≠ q) (ap : a ≠ p) (aq : a ≠ q) :
    ∃ x y, single u x p ∧ single u y q ∧ x ≠ y ∧ okMerge u x y ∧ e x = e y := by
  have one (h : H) (ah : a ≠ h) : ∃ x, single u x h ∧ e x = c a := by
    obtain ⟨i,hi⟩ := (m.cover h a).mpr ah
    refine ⟨u h i,?_,hi⟩
    intro k
    constructor
    · intro hk
      by_contra ne
      obtain ⟨b,hb⟩ := complete (u h i) ⟨h,k,ne,⟨i,rfl⟩,hk⟩
      have ba : b = a := by_contra fun n => missing m hi ((hb a).mpr n)
      exact absent _ (ba ▸ hb)
    · rintro rfl
      exact ⟨i,rfl⟩
  obtain ⟨x,hx,xe⟩ := one p ap
  obtain ⟨y,hy,ye⟩ := one q aq
  have ne : x ≠ y := by
    rintro rfl
    exact pq ((hx q).mp ((hy q).mpr rfl))
  exact ⟨x,y,hx,hy,ne,merge_ok m ne (xe.trans ye.symm),xe.trans ye.symm⟩

private theorem transfer {E : Type} (m : Fits u e c) (g : D → E) (e' : E → ℚ)
    (r : ℚ → ℚ) (ri : Injective r)
    (same : ∀ h i, e' (g (u h i)) = r (e (u h i))) :
    Fits (fun h i => g (u h i)) e' (r ∘ c) := by
  constructor
  · simp only [Function.comp_apply,same,ri.eq_iff]
    exact m.cover
  · simp only [Function.comp_apply,same,ri.eq_iff,Ne]
    exact m.apart

private theorem no_repeats (m : Fits u e c) {x : D} {h k : H}
    (hh : twice u x h) (hk : twice u x k) : h = k := by
  have lift (p : H) (a : twice u x p) :
      ∃ i j, i ≠ j ∧ e (u p i) = e x ∧ e (u p j) = e x := by
    obtain ⟨i,j,ij,hi,hj⟩ := a
    exact ⟨i,j,ij,congrArg e hi,congrArg e hj⟩
  exact twice_unique m h k (lift h hh) (lift k hk)

-- Equality permits elimination by cross multiplication at any nonzero pivot.
variable {F : Type} [AddCommGroup F] [Module ℚ F]

private def project (x y : F) (p : F → ℚ) (z : F) : F :=
  p (x - y) • z - p z • (x - y)

private theorem pivot {v : Tab F} (f : F →ₗ[ℚ] ℚ) (m : Fits v f c)
    (x y : F) (eq : f x = f y) (p : F → ℚ) (good : p (x - y) ≠ 0) :
    Fits (fun h i => project x y p (v h i)) f (fun j => p (x-y) * c j) := by
  apply transfer m (project x y p) f (fun z => p (x-y) * z)
    (fun _ _ h => mul_left_cancel₀ good h)
  intro h i
  simp [project,map_sub,map_smul,eq]

/- Every nonterminal branch forces one admissible equality. -/
private inductive Choice (u : Tab D) : (D → D → Prop) → Prop
  | forced (x y : D) (a : H) (ne : x ≠ y) (hx : exactMask u x a) (hy : exactMask u y a) :
      Choice u (fun l r => l = x ∧ r = y)
  | sparse (x : D) (hs : shared u x) (p q : H) (pq : p ≠ q)
      (hp : ¬hit u x p) (hq : ¬hit u x q) :
      Choice u (fun l r => l = x ∧ (hit u r p ∨ hit u r q))
  | fresh (complete : ∀ x, shared u x → ∃ a, exactMask u x a)
      (a : H) (absent : ∀ x, ¬exactMask u x a)
      (p q : H) (pq : p ≠ q) (ap : a ≠ p) (aq : a ≠ q) :
      Choice u (fun l r => single u l p ∧ single u r q)

private theorem choose_branch {B : D → D → Prop} (m : Fits u e c) (b : Choice u B) :
    ∃ x y, B x y ∧ x ≠ y ∧ okMerge u x y ∧ e x = e y := by
  cases b with
  | forced x y a ne hx hy =>
    have eq := pair_forced m hx hy
    exact ⟨x,y,⟨rfl,rfl⟩,ne,merge_ok m ne eq,eq⟩
  | sparse x hs p q pq hp hq =>
    obtain ⟨y,hy,h⟩ := grow m hs p q pq hp hq
    exact ⟨x,y,⟨rfl,hy⟩,h⟩
  | fresh complete a absent p q pq ap aq =>
    obtain ⟨x,y,hx,hy,h⟩ := new_target m complete a absent p q pq ap aq
    exact ⟨x,y,⟨hx,hy⟩,h⟩

private abbrev Legal (D : Type) := (D → ℚ) → Prop
private def Refuted (u : Tab D) (L : Legal D) : Prop :=
  ∀ (e : D → ℚ) (c : H → ℚ), L e → Fits u e c → False

private theorem full_stop (L : Legal D) (x : D) (every : ∀ h, hit u x h) :
    Refuted u L := fun _ _ _ m => no_full m x every

private theorem repeated_stop (L : Legal D) (x : D) (h k : H) (ne : h ≠ k)
    (hh : twice u x h) (hk : twice u x k) :
    Refuted u L := fun _ _ _ m => ne (no_repeats m hh hk)

private theorem impossible_stop (L : Legal D) (absurd : ∀ e, ¬L e) : Refuted u L :=
  fun e _ he _ => absurd e he

private theorem branch {L : Legal D} {B : D → D → Prop}
    (b : Choice u B)
    (children : ∀ x y, B x y → x ≠ y → okMerge u x y →
      Refuted u (fun e => L e ∧ e x = e y)) :
    Refuted u L := by
  intro e c le m
  obtain ⟨x,y,hxy,ne,ok,eq⟩ := choose_branch m b
  exact children x y hxy ne ok e c ⟨le,eq⟩ m

private theorem transition {E : Type} {L : Legal D} {M : Legal E}
    (g : D → E)
    (advance : ∀ e, L e → ∃ f r, M f ∧ Injective r ∧
      ∀ h i, f (g (u h i)) = r (e (u h i)))
    (child : Refuted (fun h i => g (u h i)) M) : Refuted u L := by
  intro e c le m
  obtain ⟨f,r,mf,ri,same⟩ := advance e le
  exact child f _ mf (transfer m g f r ri same)
end J.Projection
end

section
namespace J.Chart

open Function J.Projection

variable {A B C D : Type}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]

/- Projected values use independent linear functionals on row and column forms.
The extra relative shift of the two row blocks can be a row coordinate. -/
private def Feasible (X : I → A) (Y : I → B) (P : Tab I) : Prop :=
  ∃ (f : A →ₗ[ℚ] ℚ) (g : B →ₗ[ℚ] ℚ) (c : H → ℚ),
    Injective (f ∘ X) ∧ Injective (g ∘ Y) ∧
    Fits (fun h i => f (X i) + g (Y (P h i))) id c

/- Relabelling the six matchings permutes the omissions. Each matching
may reorder its own seven entries. An injective transform preserves ties. -/
private theorem reorder {u v : Tab ℚ} {c : H → ℚ} (m : Fits u id c)
    (p : Equiv.Perm H) (a : H → Equiv.Perm I)
    (r : ℚ → ℚ) (inj : Injective r)
    (h : ∀ k i, v k i = r (u (p k) (a k i))) :
    Fits v id (fun k => r (c (p k))) := by
  constructor
  · intro k j
    simp only [id_eq,h,inj.eq_iff]
    constructor
    · rintro ⟨i,hi⟩ eq
      exact (m.cover (p k) (p j)).mp ⟨a k i,hi⟩ (congrArg p eq)
    · intro ne
      obtain ⟨i,hi⟩ := (m.cover (p k) (p j)).mpr (p.injective.ne ne)
      exact ⟨(a k).symm i,by rw [Equiv.apply_symm_apply]; exact hi⟩
  · intro k l kl i h1 h2 h3
    simp only [id_eq,h,inj.eq_iff] at h1 h2 h3
    apply m.apart (p k) (p l) (p.injective.ne kl) (a k i)
    · rcases h1 with nt|⟨x,y,ne,hx,hy⟩
      · exact .inl (fun j => by simpa only [Equiv.apply_symm_apply,id_eq,ne_eq,inj.eq_iff] using nt (p.symm j))
      · exact .inr ⟨a k x,a k y,(a k).injective.ne ne,hx,hy⟩
    · obtain ⟨j,hj⟩ := h2
      exact ⟨a l j,hj⟩
    · rcases h3 with nt|⟨x,y,ne,hx,hy⟩
      · exact .inl (fun j => by simpa only [Equiv.apply_symm_apply,id_eq,ne_eq,inj.eq_iff] using nt (p.symm j))
      · exact .inr ⟨a l x,a l y,(a l).injective.ne ne,hx,hy⟩

/- A larger chart excludes every affine image that preserves the matching
pattern up to permutation. Neither map is required to be invertible. -/
private theorem dominate {X : I → A} {Y : I → B} {P : Tab I}
    {U : I → C} {V : I → D} {Q : Tab I}
    (a b : Equiv.Perm I) (p : Equiv.Perm H)
    (F : C →ₗ[ℚ] A) (G : D →ₗ[ℚ] B) (x : A) (y : B)
    (hx : ∀ i, X (a i) = F (U i) + x)
    (hy : ∀ i, Y (b i) = G (V i) + y)
    (hp : ∀ h i, P (p h) (a i) = b (Q h i)) :
    Feasible X Y P → Feasible U V Q := by
  rintro ⟨f,g,c,xi,yi,m⟩
  refine ⟨f.comp F,g.comp G,fun k => c (p k) - (f x + g y),?_,?_,?_⟩
  · intro i j eq
    apply a.injective
    apply xi
    simp only [Function.comp_apply,hx,map_add,LinearMap.comp_apply] at eq ⊢
    rw [eq]
  · intro i j eq
    apply b.injective
    apply yi
    simp only [Function.comp_apply,hy,map_add,LinearMap.comp_apply] at eq ⊢
    rw [eq]
  · apply reorder m p (fun _ => a) (fun z => z - (f x + g y)) (fun _ _ eq => sub_left_inj.mp eq)
    intro k i
    simp only [LinearMap.comp_apply,hx,hp,hy,map_add]
    ring

end J.Chart
end

section
namespace J.Cut
open Finset Function Projection
private abbrev Fam := H → Equiv.Perm I
private abbrev Seq := I → ℚ
private def obeys (P S : Fam) (X Y : Seq) : Prop :=
  ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)
private def same (A B X Y : Seq) : Prop :=
  ∀ i j k l, A i + B j = A k + B l → X i + Y j = X k + Y l

/- A rational chart retaining just the simultaneous ties. -/
private theorem simultaneous (P S : Fam) (X Y Z W : Seq)
    (xi : Injective X) (yi : Injective Y)
    (add : obeys P S X Y) (dual : obeys P S Z W)
    (sz : 6 ≤ (univ.image fun i => (X i + Y i, Z i + W i)).card) :
    ∃ A B, obeys P S A B ∧ Injective A ∧ Injective B ∧
      6 ≤ (univ.image fun i => A i+B i).card ∧
      same A B X Y ∧ same A B Z W := by
  let r := fun i => ![X i,Z i]
  let c := fun j => ![Y j,W j]
  let s := univ.image fun p : I × I => r p.1 + c p.2
  obtain ⟨f,hf⟩ := rational_projection s
  have mem (i j) : r i + c j ∈ s := mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  let A := f ∘ r
  let B := f ∘ c
  have law : obeys P S A B := by
    intro h i
    simp only [A,B,comp_apply,← map_add]
    apply congrArg f
    funext k
    fin_cases k
    · exact add h i
    · exact dual h i
  have both (i j k l) (he : A i + B j = A k + B l) : r i + c j = r k + c l :=
    hf (mem i j) (mem k l) (by rw [map_add,map_add]; exact he)
  have l : same A B X Y := fun i j k m he => congrFun (both i j k m he) 0
  have d : same A B Z W := fun i j k m he => congrFun (both i j k m he) 1
  have ai : Injective A := fun i j he =>
    xi (add_right_cancel (l i 0 j 0 (by rw [he])))
  have bi : Injective B := fun i j he =>
    yi (add_left_cancel (l 0 i 0 j (by rw [he])))
  let T := fun i => r i + c i
  let g := fun x : Fin 2 → ℚ => (x 0,x 1)
  have card : 6 ≤ (univ.image T).card := by
    have low : 6 ≤ ((univ.image T).image g).card := by rw [image_image]; exact sz
    exact low.trans card_image_le
  have sub : univ.image T ⊆ s := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem i i
  refine ⟨A,B,law,ai,bi,?_,l,d⟩
  have e : (fun i => A i+B i) = f ∘ T := by
    funext i
    simp only [A,B,T,comp_apply,map_add]
  rw [e,←image_image,card_image_iff.mpr (hf.mono sub)]
  exact card

private def stable (S : Fam) (T : Finset I) : Prop := ∀ h i, S h i ∈ T ↔ i ∈ T
private def used (P : Fam) : Finset (I × I) := univ.image fun p : H × I => (p.2, P p.1 p.2)
private def Independent (P : Fam) : Prop :=
  ∀ t : H → ℚ, ∑ h, t h = 0 →
    (∀ i j, (∑ h, if P h i = j then t h else 0) = 0) → ∀ h, t h = 0

private structure Scene (T : Finset I) (P S : Fam) (A B X Y Z W : Seq) (c : H → ℚ) : Prop where
  cut : stable S T
  p0 : P 0 = Equiv.refl _
  s0 : S 0 = Equiv.refl _
  move : ∀ i, ∃ h, P h i ≠ i
  ai : Injective A
  bi : Injective B
  count : 6 ≤ (univ.image fun i => A i+B i).card
  law : obeys P S A B
  left : same A B X Y
  right : same A B Z W
  xi : Injective X
  yi : Injective Y
  zi : Injective Z
  wi : Injective W
  ci : Injective c
  fit : Fits (fun h i => Z i + Y (P h i)) id c

private def Realised (T : Finset I) : Prop :=
  ∃ P S A B X Y Z W c, Scene T P S A B X Y Z W c

private theorem central (T : Finset I) (P S : Fam) (p0 : P 0 = Equiv.refl _)
    (s0 : S 0 = Equiv.refl _) (move : ∀ i, ∃ h, P h i ≠ i)
    (cut : stable S T) (X Y Z W : Seq) (c : H → ℚ)
    (xi : Injective X) (yi : Injective Y) (zi : Injective Z) (wi : Injective W)
    (ci : Injective c) (add : obeys P S X Y) (dual : obeys P S Z W)
    (sz : 6 ≤ (univ.image fun i => (X i + Y i, Z i + W i)).card)
    (fit : Fits (fun h i => Z i + Y (P h i)) id c) : Realised T := by
  obtain ⟨A,B,law,ai,bi,count,l,r⟩ := simultaneous P S X Y Z W xi yi add dual sz
  exact ⟨P,S,A,B,X,Y,Z,W,c,cut,p0,s0,move,ai,bi,count,law,l,r,xi,yi,zi,wi,ci,fit⟩

private theorem normalise (T : Finset I) (P S : Fam) (p0 : P 0 = Equiv.refl _)
    (s0 : S 0 = Equiv.refl _) (move : ∀ i, ∃ h, P h i ≠ i)
    (cut : stable S T ∨ stable (fun h => (P h).symm.trans (S h)) T)
    (X Y Z W : Seq) (c : H → ℚ) (a : Match P S X Y Z W c) : Realised T := by
  have fit : Fits (fun h i => Z i + Y (P h i)) id c := ⟨a.cover,a.apart⟩
  rcases cut with st|st
  · apply central T P S p0 s0 move st X Y Z W c a.xi a.yi a.zi a.wi a.ci a.add a.dual _ fit
    let f := fun i => (X i + Y i, Z i + W i)
    have h : 6 ≤ ((univ.image f).image Prod.fst).card := by rw [image_image]; exact a.sz
    exact h.trans card_image_le
  let Q := fun h => (P h).symm
  let E := fun h => (P h).symm.trans (S h)
  have q0 : Q 0 = Equiv.refl _ := by simp only [Q,p0]; rfl
  have e0 : E 0 = Equiv.refl _ := by simp only [E,p0,s0]; rfl
  have mv (i) : ∃ h, Q h i ≠ i := by
    obtain ⟨h,ne⟩ := move i
    refine ⟨h,fun e => ne ?_⟩
    exact (congrArg (P h) e.symm).trans ((P h).apply_symm_apply i)
  have add : obeys Q E W Z := by
    intro h i
    have e := a.dual h ((P h).symm i)
    rw [Equiv.apply_symm_apply] at e
    simp only [Q,E,Equiv.trans_apply]
    linarith only [e]
  have dual : obeys Q E Y X := by
    intro h i
    have e := a.add h ((P h).symm i)
    rw [Equiv.apply_symm_apply] at e
    simp only [Q,E,Equiv.trans_apply]
    linarith only [e]
  have fit' : Fits (fun h i => Y i + Z (Q h i)) id c := by
    refine J.Chart.reorder fit (Equiv.refl H) Q id injective_id ?_
    intro h i
    simp only [Q,Equiv.refl_apply,id_eq,Equiv.apply_symm_apply,add_comm]
  apply central T Q E q0 e0 mv st W Z Y X c a.wi a.zi a.yi a.xi a.ci add dual _ fit'
  let f := fun i => (W i + Z i, Y i + X i)
  have h : 6 ≤ ((univ.image f).image Prod.snd).card := by
    rw [image_image]
    change 6 ≤ (univ.image fun i => Y i + X i).card
    simp_rw [show ∀ i, Y i + X i = X i + Y i from fun i => add_comm _ _]
    exact a.sz
  exact h.trans card_image_le

end J.Cut
end

section
namespace J.Cut
open Finset Function
open scoped Pointwise

private def hits (R C : Finset ℚ) (s : ℚ) := C.filter (fun y => s-y ∈ R)

private theorem gap_bound (R C S : Finset ℚ) (k : ℕ) (hr : 2 ≤ R.card)
    (hs : S.Nonempty) (k2 : C.card + 2 ≤ 2*k)
    (rich : ∀ s ∈ S, k ≤ (hits R C s).card) :
    (S.card + S.card - 2) * (2*k-C.card) < R.card * R.card - R.card := by
  let D := (S - S).erase 0
  let P := R.offDiag
  let f := fun p : ℚ × ℚ => p.1-p.2
  have big : S.card + S.card - 2 ≤ D.card := by
    have ne : (-S).Nonempty := by simpa using hs
    have h := cauchy_davenport_of_isAddTorsionFree hs ne
    rw [card_neg, ←sub_eq_add_neg] at h
    have lo : (S - S).card - 1 ≤ D.card := pred_card_le_card_erase
    omega
  have weight (d) (hd : d ∈ D) : 2*k-C.card ≤ (P.filter fun p => f p = d).card := by
    obtain ⟨nz,m⟩ := mem_erase.mp hd
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp m
    let A := hits R C s
    let B := hits R C t
    have union : A ∪ B ⊆ C := union_subset (filter_subset ..) (filter_subset ..)
    have less := card_le_card union
    have eq := card_union_add_card_inter A B
    have lo : k ≤ A.card := rich s hs
    have hi : k ≤ B.card := rich t ht
    apply le_trans (show 2*k-C.card ≤ (A ∩ B).card by omega)
    apply card_le_card_of_injOn (fun y => (s-y,t-y))
    · intro y hy
      obtain ⟨a,b⟩ := mem_inter.mp hy
      refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_filter.mp a).2,(mem_filter.mp b).2,?_⟩,?_⟩
      · intro he
        exact nz (sub_eq_zero.mpr (sub_left_inj.mp he))
      · simp only [f]
        ring
    · exact fun _ _ _ _ e => sub_right_inj.mp (congrArg Prod.fst e)
  have bound := sum_le_sum weight
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at bound
  have miss : (P.filter fun p => f p ∈ D) ⊂ P := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hr
    obtain ⟨a,ha,bot⟩ := exists_min_image R id ⟨x,hx⟩
    obtain ⟨b,hb,top⟩ := exists_max_image R id ⟨x,hx⟩
    simp only [id_eq] at bot top
    have ab : a ≠ b := by
      intro eq
      exact ne (le_antisymm ((top x hx).trans (eq.ge.trans (bot y hy)))
        ((top y hy).trans (eq.ge.trans (bot x hx))))
    refine ⟨filter_subset ..,?_⟩
    intro full
    have hd : b-a ∈ D :=
      (mem_filter.mp (full (show (b,a) ∈ P from mem_offDiag.mpr ⟨hb,ha,ab.symm⟩))).2
    have one : (P.filter fun p => f p = b-a).card ≤ 1 := by
      apply card_le_one.mpr
      have sole (p : ℚ × ℚ) (hp : p ∈ P.filter fun p => f p = b-a) : p = (b,a) := by
        obtain ⟨mem,eq⟩ := mem_filter.mp hp
        obtain ⟨h1,h2,_⟩ := mem_offDiag.mp mem
        change p.1-p.2 = b-a at eq
        exact Prod.ext (by dsimp; linarith only [eq,top _ h1,bot _ h2])
          (by dsimp; linarith only [eq,top _ h1,bot _ h2])
      exact fun p hp q hq => (sole p hp).trans (sole q hq).symm
    have := weight (b-a) hd
    omega
  have strict := card_lt_card miss
  have step := (Nat.mul_le_mul_right (2*k-C.card) big).trans bound
  rw [show P = R.offDiag from rfl,offDiag_card] at strict
  exact lt_of_le_of_lt step strict

private theorem four_gaps (R C S : Finset ℚ) (hr : R.card=4) (hc : C.card=4) (hs : S.card=4)
    (rich : ∀ s ∈ S, 3 ≤ (hits R C s).card) : False := by
  have bad := gap_bound R C S 3 (by omega) (card_pos.mp (by omega)) (by omega) rich
  rw [hr,hc,hs] at bad
  exact (by decide : ¬((4+4-2)*(2*3-4) < 4*4-4)) bad

variable {α β : Type} [DecidableEq α] {I : Finset α} {C : Finset ℚ}
    {T : Finset β} {X : α → ℚ} {p : β → α → ℚ}

/- A family of assignments using the same columns and same multiset
of sums. The row and assignment indices need not be numbers. -/
private structure Deck (I : Finset α) (C : Finset ℚ) (T : Finset β)
    (X : α → ℚ) (p : β → α → ℚ) : Prop where
  xi : Injective X
  bij : ∀ h ∈ T, Set.InjOn (p h) ↑I
  maps : ∀ h ∈ T, ∀ i ∈ I, p h i ∈ C
  ext : ∀ h ∈ T, ∀ g ∈ T, (∀ i ∈ I, p h i = p g i) → h = g
  mult : ∀ h ∈ T, ∀ g ∈ T, ∀ s : ℚ, (I.filter fun i => X i + p h i = s).card =
    (I.filter fun i => X i + p g i = s).card

private def fibre (T : Finset β) (p : β → α → ℚ) (i : α) (y : ℚ) :=
  T.filter fun h => p h i = y

private theorem Deck.remove (a : Deck I C T X p) (i) (hi : i ∈ I) (y) :
    Deck (I.erase i) (C.erase y) (fibre T p i y) X p := by
  refine ⟨a.xi,?_,?_,?_,?_⟩
  · intro h hh
    exact (a.bij h (mem_filter.mp hh).1).mono (erase_subset ..)
  · intro h hh j hj
    obtain ⟨ht,eq⟩ := mem_filter.mp hh
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    exact mem_erase.mpr ⟨fun e => ne (a.bij h ht mem hi (e.trans eq.symm)),a.maps h ht j mem⟩
  · intro h hh g hg same
    obtain ⟨ht,e⟩ := mem_filter.mp hh
    obtain ⟨gt,f⟩ := mem_filter.mp hg
    apply a.ext h ht g gt
    intro j hj
    by_cases eq : j = i
    · subst j; exact e.trans f.symm
    · exact same j (mem_erase.mpr ⟨eq,hj⟩)
  · intro h hh g hg s
    obtain ⟨ht,e⟩ := mem_filter.mp hh
    obtain ⟨gt,f⟩ := mem_filter.mp hg
    have eq := a.mult h ht g gt s
    simp only [card_filter] at eq ⊢
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ (fun j => if X j + p g j = s then 1 else 0) hi,
      e,f,add_right_inj] at eq
    exact eq

omit [DecidableEq α] in
private theorem Deck.mass (a : Deck I C T X p) (r : ℕ)
    (cap : ∀ i ∈ I, ∀ y ∈ C, (fibre T p i y).card ≤ r)
    (h) (hh : h ∈ T) (s) :
    T.card * (I.filter fun i => X i + p h i = s).card ≤
      (hits (I.image X) C s).card * r := by
  let H := hits (I.image X) C s
  let E := (T ×ˢ I).filter fun q => X q.2 + p q.1 q.2 = s
  let col := fun q : β × α => p q.1 q.2
  have sub : ∀ q ∈ E, col q ∈ H := by
    intro q hq
    obtain ⟨hm,eq⟩ := mem_filter.mp hq
    obtain ⟨ht,hi⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨a.maps _ ht _ hi,
      mem_image.mpr ⟨q.2,hi,eq_sub_iff_add_eq.mpr eq⟩⟩
  have sz (y) (hy : y ∈ H) : (E.filter fun q => col q = y).card ≤ r := by
    obtain ⟨yc,im⟩ := mem_filter.mp hy
    obtain ⟨i,hi,ei⟩ := mem_image.mp im
    have atRow (q) (hq : q ∈ E.filter fun q => col q = y) : q.2 = i := by
      obtain ⟨mem,e⟩ := mem_filter.mp hq
      have z := (mem_filter.mp mem).2
      change p q.1 q.2 = y at e
      rw [e] at z
      exact a.xi ((eq_sub_iff_add_eq.mpr z).trans ei.symm)
    apply le_trans _ (cap i hi y yc)
    apply card_le_card_of_injOn Prod.fst
    · intro q hq
      obtain ⟨mem,e⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp mem).1).1,?_⟩
      rw [←atRow q hq]
      exact e
    · exact fun q hq v hv eq => Prod.ext eq ((atRow q hq).trans (atRow v hv).symm)
  have ub := sum_le_sum sz
  rw [← card_eq_sum_card_fiberwise sub,sum_const,smul_eq_mul] at ub
  have eq : E.card = T.card * (I.filter fun i => X i + p h i = s).card := by
    have e : E.card = ∑ g ∈ T, (I.filter fun i => X i + p g i = s).card := by
      simp only [E,card_filter,sum_product]
    rw [e, sum_congr rfl (fun g hg => a.mult g hg h hh s),sum_const,smul_eq_mul]
  rw [eq] at ub
  exact ub

omit [DecidableEq α] in
private theorem Deck.bound (a : Deck I C T X p) (eq : I.card=C.card)
    (small : 2 ≤ C.card) (r k : ℕ) (k2 : C.card + 2 ≤ 2*k)
    (high : C.card*C.card-C.card ≤ (C.card+C.card-2)*(2*k-C.card))
    (cap : ∀ i ∈ I, ∀ y ∈ C, (fibre T p i y).card ≤ r)
    (many : C.card * r < T.card*2) (mass : (k-1)*r < T.card) : False := by
  have ne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨h,hh⟩ := ne
  let u := fun i => X i + p h i
  have inj : Set.InjOn u ↑I := by
    intro i hi j hj same
    by_contra ij
    have repeats : 2 ≤ (I.filter fun t => X t + p h t = u i).card :=
      one_lt_card.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,j,mem_filter.mpr ⟨hj,same.symm⟩,ij⟩
    have step := (Nat.mul_le_mul_left T.card repeats).trans (a.mass r cap h hh (u i))
    have ub := Nat.mul_le_mul_right r (show (hits (I.image X) C (u i)).card ≤ C.card from
      card_filter_le ..)
    exact many.not_ge (step.trans ub)
  have sz : (I.image u).card = C.card := (card_image_iff.mpr inj).trans eq
  have sx : (I.image X).card = C.card := (card_image_of_injective _ a.xi).trans eq
  have rich (s) (hs : s ∈ I.image u) : k ≤ (hits (I.image X) C s).card := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    have single : 1 ≤ (I.filter fun t => X t + p h t = u i).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    have step := (Nat.mul_le_mul_left T.card single).trans (a.mass r cap h hh (u i))
    rw [Nat.mul_one] at step
    by_contra! bad
    exact mass.not_ge (step.trans (Nat.mul_le_mul_right r (by omega)))
  have z := gap_bound (I.image X) C (I.image u) k (by omega) (card_pos.mp (by omega)) k2 rich
  rw [sx,sz] at z
  exact high.not_gt z

omit [DecidableEq α] in
private theorem Deck.one (a : Deck I C T X p) (hc : C.card = 1) : T.card ≤ 1 := by
  apply card_le_one.mpr
  intro h hh g hg
  apply a.ext h hh g hg
  intro i hi
  exact card_le_one.mp hc.le _ (a.maps _ hh i hi) _ (a.maps _ hg i hi)

private theorem Deck.two (a : Deck I C T X p) (hi : I.card=2) (hc : C.card = 2) : T.card ≤ 1 := by
  by_contra! big
  apply a.bound (by omega) (by omega) 1 2 (by omega) (by rw [hc]; decide) _ (by omega) (by omega)
  exact fun i h y m => (a.remove i h y).one (by rw [card_erase_of_mem m,hc])

private theorem Deck.three (a : Deck I C T X p) (hi : I.card=3) (hc : C.card = 3) : T.card ≤ 2 := by
  by_contra! big
  apply a.bound (by omega) (by omega) 1 3 (by omega) (by rw [hc]; decide) _ (by omega) (by omega)
  exact fun i h y m => (a.remove i h y).two (by rw [card_erase_of_mem h,hi])
    (by rw [card_erase_of_mem m,hc])

private theorem Deck.four (a : Deck I C T X p) (hi : I.card=4) (hc : C.card = 4) : T.card ≤ 4 := by
  by_contra! big
  apply a.bound (by omega) (by omega) 2 3 (by omega) (by rw [hc]) _ (by omega) (by omega)
  exact fun i h y m => (a.remove i h y).three (by rw [card_erase_of_mem h,hi])
    (by rw [card_erase_of_mem m,hc])

end J.Cut
end

section
namespace J.Cut
open Finset Function Projection
open scoped Classical

variable {T : Finset I} {P S : Fam} {A B X Y Z W : Seq} {c : H → ℚ}

private def block (T : Finset I) (P : Fam) (h : H) : ↥T → I := fun i => P h i
private def columns (T : Finset I) (P : Fam) (B : Seq) (h : H) := T.image (B ∘ P h)
private def colFam (T : Finset I) (P : Fam) (B : Seq) := univ.image (columns T P B)

private theorem Scene.ind (a : Scene T P S A B X Y Z W c) : Independent P := by
  have add : obeys P S X Y := fun h i => a.left _ _ _ _ (a.law h i)
  have dual : obeys P S Z W := fun h i => a.right _ _ _ _ (a.law h i)
  exact (three_trades X Y Z W P S add dual (no_trade _ c a.ci a.fit.cover a.fit.apart)).1

private theorem Scene.support (a : Scene T P S A B X Y Z W c) : 18 ≤ (used P).card := by
  have add : obeys P S X Y := fun h i => a.left _ _ _ _ (a.law h i)
  have dual : obeys P S Z W := fun h i => a.right _ _ _ _ (a.law h i)
  exact (all_support X Y Z W c P S add dual _ (fun _ _ => rfl) a.fit.cover a.fit.apart).1

private theorem Scene.distinct (a : Scene T P S A B X Y Z W c) : Injective P := by
  intro h k eq
  by_contra ne
  obtain ⟨i,hi⟩ := (a.fit.cover h k).mpr (Ne.symm ne)
  rw [eq] at hi
  exact (a.fit.cover k k).mp ⟨i,hi⟩ rfl

private theorem Scene.big (a : Scene T P S A B X Y Z W c) (n : T.card = 3) :
    5 ≤ (univ.image (block (univ \ T) P)).card := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp n
  exact five_large P S A B a.ai a.bi a.distinct a.law i j k ij jk ik.symm a.cut a.ind

private theorem Scene.small (a : Scene T P S A B X Y Z W c) (n : T.card = 3) :
    2 ≤ (colFam T P B).card := by
  by_contra low
  have same : (colFam T P B).card ≤ 1 := by omega
  have eq (h : H) : columns T P B h = T.image B := by
    have t : columns T P B h = columns T P B 0 :=
      card_le_one.mp same _ (mem_image_of_mem (columns T P B) (mem_univ h)) _
        (mem_image_of_mem (columns T P B) (mem_univ (0:H)))
    simpa [columns,a.p0] using t
  let D := univ \ T
  have st (h : H) (i) : S h i ∈ D ↔ i ∈ D := by simp [D,a.cut h i]
  have maps (h : H) (i) (hi : i ∈ D) : P h i ∈ D := by
    refine mem_sdiff.mpr ⟨mem_univ _,fun mem => ?_⟩
    have bh : B (P h i) ∈ columns T P B h := by
      rw [eq]; exact mem_image_of_mem _ mem
    obtain ⟨j,hj,ho⟩ := mem_image.mp bh
    have ji := (P h).injective (a.bi ho)
    exact (mem_sdiff.mp hi).2 (ji ▸ hj)
  have tags (h : H) (s : ℚ) :
      (univ.filter fun i : ↥D => A i + B (P h i) = s).card =
      (D.filter fun i => A i+B i = s).card := by
    refine card_bij (fun i _ => S h i) ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨(st h i).mpr i.property, (a.law h i).symm.trans (mem_filter.mp hi).2⟩
    · exact fun i _ j _ e => Subtype.ext ((S h).injective e)
    · intro i hi
      obtain ⟨j,rfl⟩ := (S h).surjective i
      obtain ⟨mem,l⟩ := mem_filter.mp hi
      exact ⟨⟨j,(st h j).mp mem⟩,mem_filter.mpr ⟨mem_univ _,(a.law h j).trans l⟩,rfl⟩
  have d : Deck (univ : Finset ↥D) (D.image B) (univ.image (block D P))
      (fun i => A i) (fun v i => B (v i)) := by
    refine ⟨a.ai.comp Subtype.val_injective,?_,?_,?_,?_⟩
    · intro v hv
      obtain ⟨h,_,rfl⟩ := mem_image.mp hv
      exact (a.bi.comp ((P h).injective.comp Subtype.val_injective)).injOn
    · intro v hv i _
      obtain ⟨h,_,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem _ (maps h i i.property)
    · exact fun v _ u _ he => funext fun i => a.bi (he i (mem_univ _))
    · intro v hv u hu s
      obtain ⟨h,_,rfl⟩ := mem_image.mp hv
      obtain ⟨k,_,rfl⟩ := mem_image.mp hu
      exact (tags h s).trans (tags k s).symm
  have m : D.card = 4 := by rw [card_sdiff_of_subset (subset_univ _),n,card_univ,Fintype.card_fin]
  have bound := d.four (by rw [card_univ,Fintype.card_coe,m]) (by rw [card_image_of_injective _ a.bi,m])
  exact (show ¬(5:ℕ) ≤ 4 by decide) ((a.big n).trans bound)

end J.Cut
namespace J.Cut
open Finset Function

/- In a seven-symbol alphabet, at most five triples have the same total.
    Each symbol occurs at most twice, apart from a unique possible centre. -/
private theorem triple_cap (C : Finset ℚ) (F : Finset (Finset ℚ)) (σ : ℚ) (hc : C.card = 7)
    (fixed : ∀ t ∈ F, t ⊆ C ∧ t.card = 3 ∧ (∑ y ∈ t, y) = σ) :
    F.card ≤ 5 := by
  let a := (3*σ - ∑ z ∈ C, z)/2
  have degree (x : ℚ) (hx : x ∈ C) :
      (F.filter fun t => x ∈ t).card ≤ 2 + if x = a then 1 else 0 := by
    let D := F.filter fun t => x ∈ t
    have mem (t) (ht : t ∈ D) : x ∈ t := (mem_filter.mp ht).2
    have val (t) (ht : t ∈ D) :
        t ⊆ C ∧ (t.erase x).card = 2 ∧ (∑ y ∈ t.erase x, y) = σ - x := by
      obtain ⟨sub,n,s⟩ := fixed t (mem_filter.mp ht).1
      exact ⟨sub,by rw [card_erase_of_mem (mem t ht),n],
        eq_sub_iff_add_eq.mpr ((sum_erase_add t (fun z => z) (mem t ht)).trans s)⟩
    let W := D.biUnion fun t => t.erase x
    have sub : W ⊆ C.erase x := by
      intro y hy
      obtain ⟨t, ht, hy⟩ := mem_biUnion.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp hy).1,(val t ht).1 (mem_erase.mp hy).2⟩
    have dj : (D : Set (Finset ℚ)).PairwiseDisjoint (fun t => t.erase x) := by
      intro t ht u hu ne
      apply disjoint_left.mpr
      intro y hyt hyu
      have uniq (v) (hv : v ∈ D) (hy : y ∈ v.erase x) : v = insert x (insert y {σ-x-y}) := by
        obtain ⟨_,n,s⟩ := val v hv
        obtain ⟨z,hz⟩ := card_eq_one.mp (show ((v.erase x).erase y).card = 1 by
          rw [card_erase_of_mem hy,n])
        have e := sum_erase_add (v.erase x) (fun z => z) hy
        rw [hz,sum_singleton,s] at e
        rw [show σ-x-y = z by linarith only [e], ← hz,insert_erase hy,insert_erase (mem v hv)]
      exact ne ((uniq t ht hyt).trans (uniq u hu hyu).symm)
    have size : W.card = D.card * 2 := by
      rw [card_biUnion dj]
      exact (sum_congr rfl fun t ht => (val t ht).2.1).trans (by simp)
    have h6 : (C.erase x).card = 6 := by rw [card_erase_of_mem hx,hc]
    have le := card_le_card sub
    rw [size,h6] at le
    have sat (three : D.card = 3) : x = a := by
      have full := eq_of_subset_of_card_le sub (by rw [size,h6,three])
      have eq : (∑ y ∈ C.erase x, y) = 3*(σ-x) := by
        rw [← full,sum_biUnion dj]
        exact (sum_congr rfl fun t ht => (val t ht).2.2).trans (by simp [three,mul_sub])
      have e := sum_erase_add C (fun z => z) hx
      dsimp [a]
      linarith only [e,eq]
    change D.card ≤ _
    by_cases h : x = a
    · rw [if_pos h]; omega
    have ne : D.card ≠ 3 := mt sat h
    rw [if_neg h]
    omega
  have total : (∑ x ∈ C, (F.filter fun t => x ∈ t).card) = F.card * 3 := by
    simp_rw [card_filter]
    rw [sum_comm]
    have e (t) (ht : t ∈ F) : (∑ x ∈ C, if x ∈ t then 1 else 0 : ℕ) = 3 := by
      rw [← card_filter, filter_mem_eq_inter,inter_eq_right.mpr (fixed t ht).1,(fixed t ht).2.1]
    exact (sum_congr rfl e).trans (by simp)
  have le := sum_le_sum degree
  rw [total,sum_add_distrib,sum_const,nsmul_eq_mul,hc,sum_ite_eq'] at le
  split at le <;> omega
end J.Cut
namespace J.Cut
open Finset Function Projection
open scoped Classical
variable {T : Finset I} {P S : Fam} {A B X Y Z W : Seq} {c : H → ℚ}

private theorem Scene.columns_bound (a : Scene T P S A B X Y Z W c) (n : T.card = 3) :
    2 ≤ (colFam T P B).card ∧ (colFam T P B).card ≤ 5 := by
  refine ⟨a.small n,triple_cap (univ.image B) _ (∑ i ∈ T, B i) ?_ ?_⟩
  · rw [card_image_of_injective _ a.bi,card_univ,Fintype.card_fin]
  intro t ht
  obtain ⟨h,_,rfl⟩ := mem_image.mp ht
  unfold columns
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (mem_univ _)
  · rw [card_image_of_injective _ (a.bi.comp (P h).injective),n]
  · rw [sum_image (a.bi.comp (P h).injective).injOn]
    exact stable_sum A B (a.law h) (Or.inr (a.cut h))

end J.Cut
end

section
namespace J.Cut
open Finset Function Projection
open scoped Classical

variable {T : Finset I} {P S : Fam} {A B X Y Z W : Seq} {c : H → ℚ}

private def splitPair (T : Finset I) (P : Fam) : Prop :=
  ∃ i j r s, T = {i,j} ∧ [i,j,r,s].Nodup ∧
    (∀ h, (P h i = i ∧ P h j = j) ∨ (P h i = r ∧ P h j = s)) ∧
    2 ≤ (univ.filter fun h => P h i = i).card ∧
    (univ.filter fun h => P h i = i).card ≤ 4

private theorem Scene.pair (a : Scene T P S A B X Y Z W c) (two : T.card = 2) :
    splitPair T P := by
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp two
  have closed (h) : S h i ∈ ({i,j} : Finset I) ∧ S h j ∈ ({i,j} : Finset I) :=
    ⟨(a.cut h i).mpr (by simp),(a.cut h j).mpr (by simp)⟩
  have form (h k) : Z k + Y (P h k) = Z k - X k + (X (S h k)+Y (S h k)) := by
    rw [← a.left _ _ _ _ (a.law h k)]
    ring
  obtain ⟨lo,hi,_⟩ := two_cut _ c a.fit.cover a.fit.apart S (fun _ => Equiv.refl _)
    (fun k => Z k - X k) (fun k => X k + Y k) form i j ij closed
  have stay (h k) : S h k = k → P h k = k := by
    intro e
    have l := a.law h k
    rw [e] at l
    exact a.bi (add_left_cancel l)
  have go (h) (e : P h i ≠ i) : S h i = j ∧ S h j = i := by
    obtain ⟨x,y⟩ := closed h
    simp only [mem_insert,mem_singleton] at x y
    have p := x.resolve_left (mt (stay h i) e)
    exact ⟨p,y.resolve_right (fun q => ij ((S h).injective (p.trans q.symm)))⟩
  obtain ⟨g,ne⟩ := a.move i
  obtain ⟨p,q⟩ := go g ne
  have alt : P g j ≠ j := by
    intro eq
    have l := a.law g i
    have m := a.law g j
    rw [p] at l
    rw [q,eq] at m
    exact ne (a.bi (add_left_cancel (l.trans m)))
  have left : P g i ≠ j := by
    intro eq
    have l := a.law g i
    rw [eq,p] at l
    exact ij (a.ai (add_right_cancel l))
  have right : P g j ≠ i := by
    intro eq
    have l := a.law g j
    rw [eq,q] at l
    exact ij.symm (a.ai (add_right_cancel l))
  have stay' (h) (e : P h i = i) : S h i = i := by
    obtain ⟨x,y⟩ := closed h
    simp only [mem_insert,mem_singleton] at x y
    apply x.resolve_right
    intro r
    have l := a.law h i
    rw [r,e] at l
    have m := a.law g i
    rw [p] at m
    exact ne (a.bi (add_left_cancel (m.trans l.symm)))
  have eq : (univ.filter fun h => P h i = i) = (univ.filter fun h => S h i = i) := by
    ext h
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨stay' h,stay h i⟩
  refine ⟨i,j,P g i,P g j,rfl,?_,?_,by rw [eq]; exact lo,by rw [eq]; exact hi⟩
  · simp [ij,Ne.symm ne,Ne.symm alt,Ne.symm left,Ne.symm right]
  intro h
  by_cases e : P h i = i
  · have r := stay' h e
    have y := (closed h).2
    simp only [mem_insert,mem_singleton] at y
    exact .inl ⟨e,stay h j (y.resolve_left (fun t => ij ((S h).injective (r.trans t.symm))))⟩
  obtain ⟨r,s⟩ := go h e
  have same (k) (u : S h k = S g k) : P h k = P g k := by
    have l := a.law h k
    rw [u, ← a.law g k] at l
    exact a.bi (add_left_cancel l)
  exact .inr ⟨same i (r.trans p.symm),same j (s.trans q.symm)⟩

/- Conditions on one ordered rational table, before any projection. -/
private structure Source (q : ℕ) (T : Finset I) (P S : Fam) (A B : Seq) : Prop where
  size : T.card = q
  cut : stable S T
  p0 : P 0 = Equiv.refl _
  s0 : S 0 = Equiv.refl _
  move : ∀ i, ∃ h, P h i ≠ i
  ai : Injective A
  bi : Injective B
  count : 6 ≤ (univ.image fun i => A i+B i).card
  law : obeys P S A B
  distinct : Injective P
  ind : Independent P
  support : 18 ≤ (used P).card
  two : q = 2 → splitPair T P
  three : q = 3 → 5 ≤ (univ.image (block (univ \ T) P)).card ∧
    2 ≤ (colFam T P B).card ∧ (colFam T P B).card ≤ 5

private theorem Scene.source (a : Scene T P S A B X Y Z W c) {q : ℕ} (n : T.card = q) :
    Source q T P S A B :=
  ⟨n,a.cut,a.p0,a.s0,a.move,a.ai,a.bi,a.count,a.law,a.distinct,a.ind,a.support,
    fun h => a.pair (n.trans h),fun h => ⟨a.big (n.trans h),a.columns_bound (n.trans h)⟩⟩

end J.Cut
end

section
/- Ordered addition decks. Rows and symbols are independently sorted within
each block, while the columns have one common increasing order. -/
namespace J.Cut.Ordered
open Finset Function Projection
open scoped Classical

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private structure Deck (n : ℕ) (P S : Fam) (R C U : Seq) : Prop where
  hn : n ≤ 7
  stable : ∀ h i, (S h i).val < n ↔ i.val < n
  law : ∀ h i, R i + C (P h i) = U (S h i)
  row : ∀ i j : I, (i.val < n ↔ j.val < n) → i < j → R i < R j
  col : StrictMono C
  sym : ∀ i j : I, (i.val < n ↔ j.val < n) → i ≤ j → U i ≤ U j
  ri : Injective R
  count : 6 ≤ (univ.image U).card
  distinct : Injective P
  move : ∀ i, ∃ h k, P h i ≠ P k i
  rectangle : ∀ a b c d, a ≠ b →
    (∀ i, (P a i = P b i ∧ P c i = P d i) ∨ (P a i = P c i ∧ P b i = P d i)) → a = c

variable {n : ℕ} {P S : Fam} {R C U : Seq}

namespace Deck

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private def pos (a : Deck n P S R C U) (i : Fin n) : I := ⟨i.val,lt_of_lt_of_le i.isLt a.hn⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem pos_inj (a : Deck n P S R C U) : Injective a.pos :=
  fun i j e => Fin.ext (show (a.pos i).val = (a.pos j).val from congrArg Fin.val e)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private def p (a : Deck n P S R C U) (h : H) (i : Fin n) : I := P h (a.pos i)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem p_inj (a : Deck n P S R C U) (h : H) : Injective (a.p h) :=
  (P h).injective.comp a.pos_inj

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private noncomputable def s (a : Deck n P S R C U) (h : H) : Equiv.Perm (Fin n) :=
  let f := fun i : Fin n => (⟨(S h (a.pos i)).val,(a.stable h _).mpr i.isLt⟩ : Fin n)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i j e =>
    a.pos_inj ((S h).injective (Fin.ext (show (f i).val = (f j).val from congrArg Fin.val e))))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem pos_s (a : Deck n P S R C U) (h : H) (i : Fin n) :
    a.pos (a.s h i) = S h (a.pos i) := rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem sum (a : Deck n P S R C U) (h : H) :
    (∑ i, C (a.p h i)) = (∑ i : Fin n, (U (a.pos i) - R (a.pos i))) := by
  have law (i : Fin n) : C (a.p h i) = U (a.pos (a.s h i)) - R (a.pos i) := by
    rw [a.pos_s,← a.law]
    simp [p]
  simp_rw [law]
  rw [sum_sub_distrib,sum_sub_distrib]
  exact congrArg (fun b => b - ∑ i, R (a.pos i)) (Equiv.sum_comp (a.s h) (fun i => U (a.pos i)))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem incomparable (a : Deck n P S R C U) (h k : H) (f : Equiv.Perm (Fin n))
    (le : ∀ i, a.p h i ≤ a.p k (f i)) : ∀ i, a.p h i = a.p k (f i) := by
  intro i
  by_contra ne
  have bad : (∑ j, C (a.p h j)) < ∑ j, C (a.p k (f j)) :=
    sum_lt_sum (fun j _ => a.col.monotone (le j))
      ⟨i,mem_univ _,a.col (lt_of_le_of_ne (le i) ne)⟩
  have e := Equiv.sum_comp f (fun j => C (a.p k j))
  change (∑ j, C (a.p k (f j))) = ∑ j, C (a.p k j) at e
  rw [e,a.sum,a.sum] at bad
  exact lt_irrefl _ bad

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem compat (a : Deck n P S R C U) (h k : H) (i j : Fin n)
    (r : i ≤ j) (c : a.p h i ≤ a.p k j) (ne : i ≠ j ∨ a.p h i ≠ a.p k j) :
    a.s h i < a.s k j := by
  have ord : (a.pos i).val < n ↔ (a.pos j).val < n := iff_of_true i.isLt j.isLt
  have lt : R (a.pos i) + C (a.p h i) < R (a.pos j) + C (a.p k j) := by
    rcases ne with e | e
    · exact add_lt_add_of_lt_of_le (a.row _ _ ord (show a.pos i < a.pos j from
        lt_of_le_of_ne (show a.pos i ≤ a.pos j from r) (a.pos_inj.ne e))) (a.col.monotone c)
    · have le : R (a.pos i) ≤ R (a.pos j) := by
        rcases r.eq_or_lt with e' | l
        · rw [e']
        exact (a.row _ _ ord l).le
      exact add_lt_add_of_le_of_lt le (a.col (lt_of_le_of_ne c e))
  simp only [p,a.law] at lt
  exact lt_of_not_ge fun e => not_le_of_gt lt
    (a.sym _ _ (iff_of_true ((a.stable k _).mpr j.isLt) ((a.stable h _).mpr i.isLt)) e)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem equal_cell (a : Deck n P S R C U) (h k : H) (i : Fin n)
    (same : a.p h i = a.p k i) : U (a.pos (a.s h i)) = U (a.pos (a.s k i)) := by
  rw [a.pos_s,a.pos_s,← a.law,← a.law]
  exact congrArg (fun z => R (a.pos i) + C z) same

end Deck

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private def tail (n : ℕ) : Finset I := univ.filter (fun i => n ≤ i.val)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem sorted_block (n : ℕ) (T : Finset I) (X : Seq) (card : T.card = (tail n).card) :
    ∃ e : Equiv.Perm I, (∀ i, e i ∈ T ↔ n ≤ i.val) ∧
      ∀ i j : I, (i.val < n ↔ j.val < n) → i ≤ j → X (e i) ≤ X (e j) := by
  let flag := fun i : I => if i ∈ T then (1 : ℕ) else 0
  let f := fun i : I => toLex (flag i,X i)
  let e := Tuple.sort f
  have ord (i j : I) (le : i ≤ j) :
      flag (e i) < flag (e j) ∨ flag (e i) = flag (e j) ∧ X (e i) ≤ X (e j) :=
    Prod.Lex.toLex_le_toLex.mp (Tuple.monotone_sort f le)
  have same : (tail n).image e = T := by
    have eq : ((tail n).image e).card = T.card := by rw [card_image_of_injective _ e.injective,card]
    by_contra ne
    have a : ¬(tail n).image e ⊆ T := fun h => ne (eq_of_subset_of_card_le h eq.ge)
    have b : ¬T ⊆ (tail n).image e := fun h => ne (eq_of_subset_of_card_le h eq.le).symm
    obtain ⟨x,hx,nx⟩ := not_subset.mp a
    obtain ⟨y,hy,ny⟩ := not_subset.mp b
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,rfl⟩ := e.surjective y
    have nj : j ∉ tail n := fun h => ny (mem_image_of_mem e h)
    simp only [tail,mem_filter,mem_univ,true_and,not_le] at hi nj
    have z := ord j i (Fin.le_def.mpr (nj.le.trans hi))
    simp [flag,hy,nx] at z
  have mem (i : I) : e i ∈ T ↔ n ≤ i.val := by
    rw [← same]
    constructor
    · intro h
      obtain ⟨j,hj,eq⟩ := mem_image.mp h
      rw [← e.injective eq]
      exact (mem_filter.mp hj).2
    exact fun h => mem_image_of_mem e (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨e,mem,fun i j h le => ?_⟩
  have z : flag (e i) = flag (e j) := by
    have eq : n ≤ i.val ↔ n ≤ j.val := by omega
    simp only [flag,mem,eq]
  exact ((ord i j le).resolve_left (not_lt_of_ge z.ge)).2

end J.Cut.Ordered
end

section
namespace J.Cut.Ordered
open Finset Function Projection
open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private def rename (P : Fam) (r c : Equiv.Perm I) : Fam :=
  fun h => (r.trans (P h)).trans c.symm

variable {q n : ℕ} {T : Finset I} {P S : Fam} {A B : Seq}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem normalize (hn : n ≤ 7) (size : (tail n).card = q)
    (a : Source q T P S A B) :
    ∃ r c t : Equiv.Perm I,
      (∀ i, r i ∈ T ↔ n ≤ i.val) ∧
      Deck n (rename P r c) (rename S r t) (A ∘ r) (B ∘ c) (fun i => A (t i) + B (t i)) := by
  obtain ⟨r,hr,ir⟩ := sorted_block n T A (a.size.trans size.symm)
  obtain ⟨t,ht,it⟩ := sorted_block n T (fun i => A i + B i) (a.size.trans size.symm)
  let c := Tuple.sort B
  have ic : StrictMono (B ∘ c) := fun i j l =>
    lt_of_le_of_ne (Tuple.monotone_sort B l.le) ((a.bi.comp c.injective).ne l.ne)
  refine ⟨r,c,t,hr,hn,?_,?_,?_,ic,it,a.ai.comp r.injective,?_,?_,?_,?_⟩
  · intro h i
    have z := ht (t.symm (S h (r i)))
    rw [Equiv.apply_symm_apply,a.cut,hr] at z
    change (t.symm (S h (r i))).val < n ↔ i.val < n
    omega
  · intro h i
    change A (r i) + B (c (c.symm (P h (r i)))) =
      A (t (t.symm (S h (r i)))) + B (t (t.symm (S h (r i))))
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,a.law]
  · intro i j b l
    exact lt_of_le_of_ne (ir i j b l.le) ((a.ai.comp r.injective).ne l.ne)
  · have eq : (univ.image fun i => A (t i) + B (t i)) = univ.image fun i => A i + B i := by
      ext x
      simp only [mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨t i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨t.symm i,by rw [Equiv.apply_symm_apply]⟩
    rw [eq]
    exact a.count
  · intro h k e
    apply a.distinct
    apply Equiv.ext
    intro i
    obtain ⟨j,rfl⟩ := r.surjective i
    exact c.symm.injective (congrArg (fun g : Equiv.Perm I => g j) e)
  · intro i
    obtain ⟨h,ne⟩ := a.move (r i)
    refine ⟨h,0,c.symm.injective.ne ?_⟩
    rw [a.p0]
    exact ne
  intro h k u v hk z
  apply no_rectangle P a.ind h k u v hk
  intro i
  obtain ⟨j,rfl⟩ := r.surjective i
  rcases z j with ⟨x,y⟩ | ⟨x,y⟩
  · exact .inl ⟨c.symm.injective x,c.symm.injective y⟩
  · exact .inr ⟨c.symm.injective x,c.symm.injective y⟩

end J.Cut.Ordered
end

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
open Finset Function
open scoped Classical

/-- Ties among the first four ordered sums `U 0, U 1, U 2, U 3`. -/
def H1 : Prop :=
  ¬∃ (P S : Fin 6 → Equiv.Perm (Fin 7)) (R C U X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ),
    (∀ h i, (S h i).val < 4 ↔ i.val < 4) ∧
    (∀ h i, R i + C (P h i) = U (S h i)) ∧
    (∀ i j : Fin 7, (i.val < 4 ↔ j.val < 4) → i < j → R i < R j) ∧
    StrictMono C ∧
    (∀ i j : Fin 7, (i.val < 4 ↔ j.val < 4) → i ≤ j → U i ≤ U j) ∧
    Injective R ∧ Injective C ∧ 6 ≤ (univ.image U).card ∧
    Injective P ∧ (∀ i, ∃ h k, P h i ≠ P k i) ∧
    (∀ a b e d, a ≠ b → (∀ i, (P a i = P b i ∧ P e i = P d i) ∨ (P a i = P e i ∧ P b i = P d i)) → a = e) ∧
    (∀ i j k l, R i + C j = R k + C l → X i + Y j = X k + Y l) ∧
    (∀ i j k l, R i + C j = R k + C l → Z i + W j = Z k + W l) ∧
    Injective X ∧ Injective Y ∧ Injective Z ∧ Injective W ∧ Injective c ∧
    (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
    (∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ a b, a ≠ b ∧ Z a + Y (P h a) = Z i + Y (P h i) ∧ Z b + Y (P h b) = Z i + Y (P h i)) →
      (∃ b, Z b + Y (P k b) = Z i + Y (P h i)) →
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ a b, a ≠ b ∧ Z a + Y (P k a) = Z i + Y (P h i) ∧ Z b + Y (P k b) = Z i + Y (P h i)) →
      False) ∧
    (U 0 = U 1 ∨ U 1 = U 2 ∨ U 2 = U 3)

/-- Strictly increasing `U` on `0..3`, with every 4-subset `P h {0,1,2,3}` at lex rank `≤ 20`. -/
def H2 : Prop :=
  ¬∃ (P S : Fin 6 → Equiv.Perm (Fin 7)) (R C U X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ),
    (∀ h i, (S h i).val < 4 ↔ i.val < 4) ∧
    (∀ h i, R i + C (P h i) = U (S h i)) ∧
    (∀ i j : Fin 7, (i.val < 4 ↔ j.val < 4) → i < j → R i < R j) ∧
    StrictMono C ∧
    (∀ i j : Fin 7, (i.val < 4 ↔ j.val < 4) → i ≤ j → U i ≤ U j) ∧
    Injective R ∧ Injective C ∧ 6 ≤ (univ.image U).card ∧
    Injective P ∧ (∀ i, ∃ h k, P h i ≠ P k i) ∧
    (∀ a b e d, a ≠ b → (∀ i, (P a i = P b i ∧ P e i = P d i) ∨ (P a i = P e i ∧ P b i = P d i)) → a = e) ∧
    (∀ i j k l, R i + C j = R k + C l → X i + Y j = X k + Y l) ∧
    (∀ i j k l, R i + C j = R k + C l → Z i + W j = Z k + W l) ∧
    Injective X ∧ Injective Y ∧ Injective Z ∧ Injective W ∧ Injective c ∧
    (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
    (∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ a b, a ≠ b ∧ Z a + Y (P h a) = Z i + Y (P h i) ∧ Z b + Y (P h b) = Z i + Y (P h i)) →
      (∃ b, Z b + Y (P k b) = Z i + Y (P h i)) →
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ a b, a ≠ b ∧ Z a + Y (P k a) = Z i + Y (P h i) ∧ Z b + Y (P k b) = Z i + Y (P h i)) →
      False) ∧
    (∀ i j : Fin 7, i.val < 4 → j.val < 4 → i < j → U i < U j) ∧
    (∀ h, let S4 := ({0,1,2,3} : Finset (Fin 7)).image (P h); 0 ∈ S4 ∨ S4 = {1,2,3,4})

/-- Strictly increasing `U` on `0..3`, with max 4-subset lex rank in `{21, 22, 23}`. -/
def H3 : Prop :=
  ¬∃ (P S : Fin 6 → Equiv.Perm (Fin 7)) (R C U X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ),
    (∀ h i, (S h i).val < 4 ↔ i.val < 4) ∧
    (∀ h i, R i + C (P h i) = U (S h i)) ∧
    (∀ i j : Fin 7, (i.val < 4 ↔ j.val < 4) → i < j → R i < R j) ∧
    StrictMono C ∧
    (∀ i j : Fin 7, (i.val < 4 ↔ j.val < 4) → i ≤ j → U i ≤ U j) ∧
    Injective R ∧ Injective C ∧ 6 ≤ (univ.image U).card ∧
    Injective P ∧ (∀ i, ∃ h k, P h i ≠ P k i) ∧
    (∀ a b e d, a ≠ b → (∀ i, (P a i = P b i ∧ P e i = P d i) ∨ (P a i = P e i ∧ P b i = P d i)) → a = e) ∧
    (∀ i j k l, R i + C j = R k + C l → X i + Y j = X k + Y l) ∧
    (∀ i j k l, R i + C j = R k + C l → Z i + W j = Z k + W l) ∧
    Injective X ∧ Injective Y ∧ Injective Z ∧ Injective W ∧ Injective c ∧
    (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
    (∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ a b, a ≠ b ∧ Z a + Y (P h a) = Z i + Y (P h i) ∧ Z b + Y (P h b) = Z i + Y (P h i)) →
      (∃ b, Z b + Y (P k b) = Z i + Y (P h i)) →
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ a b, a ≠ b ∧ Z a + Y (P k a) = Z i + Y (P h i) ∧ Z b + Y (P k b) = Z i + Y (P h i)) →
      False) ∧
    (∀ i j : Fin 7, i.val < 4 → j.val < 4 → i < j → U i < U j) ∧
    ¬ (∀ h, let S4 := ({0,1,2,3} : Finset (Fin 7)).image (P h); 0 ∈ S4 ∨ S4 = {1,2,3,4}) ∧
    (∀ h, let S4 := ({0,1,2,3} : Finset (Fin 7)).image (P h); 0 ∈ S4 ∨ S4 = {1,2,3,4} ∨ S4 = {1,2,3,5} ∨ S4 = {1,2,3,6} ∨ S4 = {1,2,4,5})

/-- Strictly increasing `U` on `0..3`, with max 4-subset lex rank `≥ 24`. -/
def H4 : Prop :=
  ¬∃ (P S : Fin 6 → Equiv.Perm (Fin 7)) (R C U X Y Z W : Fin 7 → ℚ) (c : Fin 6 → ℚ),
    (∀ h i, (S h i).val < 4 ↔ i.val < 4) ∧
    (∀ h i, R i + C (P h i) = U (S h i)) ∧
    (∀ i j : Fin 7, (i.val < 4 ↔ j.val < 4) → i < j → R i < R j) ∧
    StrictMono C ∧
    (∀ i j : Fin 7, (i.val < 4 ↔ j.val < 4) → i ≤ j → U i ≤ U j) ∧
    Injective R ∧ Injective C ∧ 6 ≤ (univ.image U).card ∧
    Injective P ∧ (∀ i, ∃ h k, P h i ≠ P k i) ∧
    (∀ a b e d, a ≠ b → (∀ i, (P a i = P b i ∧ P e i = P d i) ∨ (P a i = P e i ∧ P b i = P d i)) → a = e) ∧
    (∀ i j k l, R i + C j = R k + C l → X i + Y j = X k + Y l) ∧
    (∀ i j k l, R i + C j = R k + C l → Z i + W j = Z k + W l) ∧
    Injective X ∧ Injective Y ∧ Injective Z ∧ Injective W ∧ Injective c ∧
    (∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h) ∧
    (∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ a b, a ≠ b ∧ Z a + Y (P h a) = Z i + Y (P h i) ∧ Z b + Y (P h b) = Z i + Y (P h i)) →
      (∃ b, Z b + Y (P k b) = Z i + Y (P h i)) →
      ((∀ j, c j ≠ Z i + Y (P h i)) ∨ ∃ a b, a ≠ b ∧ Z a + Y (P k a) = Z i + Y (P h i) ∧ Z b + Y (P k b) = Z i + Y (P h i)) →
      False) ∧
    (∀ i j : Fin 7, i.val < 4 → j.val < 4 → i < j → U i < U j) ∧
    ¬ (∀ h, let S4 := ({0,1,2,3} : Finset (Fin 7)).image (P h); 0 ∈ S4 ∨ S4 = {1,2,3,4} ∨ S4 = {1,2,3,5} ∨ S4 = {1,2,3,6} ∨ S4 = {1,2,4,5})

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  rintro ⟨X, Y, Z, W, c, P, S, T, hT, p0, s0, move, hX, hY, hZ, hW, hXZ, hsz,
    hadd, hdual, hST, _h4, _hle5, hcover, hapart, _hnbt⟩
  have hci : Injective c := by
    intro j₁ j₂ he
    by_contra ne
    obtain ⟨i, hi⟩ := (hcover j₁ j₂).mpr (Ne.symm ne)
    exact ((hcover j₁ j₁).mp ⟨i, hi.trans he.symm⟩) rfl
  have hreal : J.Cut.Realised T :=
    J.Cut.normalise T P S p0 s0 move (Or.inr hST) X Y Z W c
      ⟨hadd, hdual, hX, hY, hZ, hW, hXZ, hsz, hci, hcover, hapart⟩
  obtain ⟨P0, S0, A, B, X0, Y0, Z0, W0, c0, sc⟩ := hreal
  obtain ⟨r, col, t, _hr, deck⟩ := J.Cut.Ordered.normalize (n := 4) (by decide) (by decide) (sc.source hT)
  let P' := J.Cut.Ordered.rename P0 r col
  let S' := J.Cut.Ordered.rename S0 r t
  let R := A ∘ r
  let C := B ∘ col
  let U := fun i => A (t i) + B (t i)
  let X' := X0 ∘ r
  let Y' := Y0 ∘ col
  let Z' := Z0 ∘ r
  let W' := W0 ∘ col
  have hleft : ∀ i j k l, R i + C j = R k + C l → X' i + Y' j = X' k + Y' l :=
    fun i j k l he => sc.left (r i) (col j) (r k) (col l) he
  have hright : ∀ i j k l, R i + C j = R k + C l → Z' i + W' j = Z' k + W' l :=
    fun i j k l he => sc.right (r i) (col j) (r k) (col l) he
  have hfit_cov : ∀ h j, (∃ i, Z' i + Y' (P' h i) = c0 j) ↔ j ≠ h := by
    intro h j
    constructor
    · rintro ⟨i, hi⟩
      exact (sc.fit.1 h j).mp ⟨r i, by simpa [P', J.Cut.Ordered.rename, Z', Y'] using hi⟩
    · intro ne
      obtain ⟨i, hi⟩ := (sc.fit.1 h j).mpr ne
      exact ⟨r.symm i, by simpa [P', J.Cut.Ordered.rename, Z', Y'] using hi⟩
  have hfit_ap : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c0 j ≠ Z' i + Y' (P' h i)) ∨ ∃ a b, a ≠ b ∧ Z' a + Y' (P' h a) = Z' i + Y' (P' h i) ∧ Z' b + Y' (P' h b) = Z' i + Y' (P' h i)) →
      (∃ b, Z' b + Y' (P' k b) = Z' i + Y' (P' h i)) →
      ((∀ j, c0 j ≠ Z' i + Y' (P' h i)) ∨ ∃ a b, a ≠ b ∧ Z' a + Y' (P' k a) = Z' i + Y' (P' h i) ∧ Z' b + Y' (P' k b) = Z' i + Y' (P' h i)) →
      False := by
    intro h k hk i ha ⟨b, hb⟩ hc
    refine sc.fit.2 h k hk (r i) ?_ ⟨r b, by simpa [P', J.Cut.Ordered.rename, Z', Y'] using hb⟩ ?_
    · rcases ha with hnl | ⟨a₁, a₂, hne, e1, e2⟩
      · exact Or.inl fun j => by simpa [P', J.Cut.Ordered.rename, Z', Y'] using hnl j
      · exact Or.inr ⟨r a₁, r a₂, r.injective.ne hne,
          by simpa [P', J.Cut.Ordered.rename, Z', Y'] using e1,
          by simpa [P', J.Cut.Ordered.rename, Z', Y'] using e2⟩
    · rcases hc with hnl | ⟨a₁, a₂, hne, e1, e2⟩
      · exact Or.inl fun j => by simpa [P', J.Cut.Ordered.rename, Z', Y'] using hnl j
      · exact Or.inr ⟨r a₁, r a₂, r.injective.ne hne,
          by simpa [P', J.Cut.Ordered.rename, Z', Y'] using e1,
          by simpa [P', J.Cut.Ordered.rename, Z', Y'] using e2⟩
  by_cases ht : U 0 = U 1 ∨ U 1 = U 2 ∨ U 2 = U 3
  · exact h1 ⟨P', S', R, C, U, X', Y', Z', W', c0, deck.stable, deck.law, deck.row,
      deck.col, deck.sym, deck.ri, deck.col.injective, deck.count, deck.distinct,
      deck.move, deck.rectangle, hleft, hright, sc.xi.comp r.injective,
      sc.yi.comp col.injective, sc.zi.comp r.injective, sc.wi.comp col.injective,
      sc.ci, hfit_cov, hfit_ap, ht⟩
  · have hstrict : ∀ i j : Fin 7, i.val < 4 → j.val < 4 → i < j → U i < U j := by
      have h01 : U 0 ≤ U 1 := deck.sym 0 1 (by decide) (by decide)
      have h12 : U 1 ≤ U 2 := deck.sym 1 2 (by decide) (by decide)
      have h23 : U 2 ≤ U 3 := deck.sym 2 3 (by decide) (by decide)
      have hne01 : U 0 ≠ U 1 := fun e => ht (Or.inl e)
      have hne12 : U 1 ≠ U 2 := fun e => ht (Or.inr (Or.inl e))
      have hne23 : U 2 ≠ U 3 := fun e => ht (Or.inr (Or.inr e))
      intro i j hi hj hij
      have hlt01 : U 0 < U 1 := lt_of_le_of_ne h01 hne01
      have hlt12 : U 1 < U 2 := lt_of_le_of_ne h12 hne12
      have hlt23 : U 2 < U 3 := lt_of_le_of_ne h23 hne23
      fin_cases i <;> fin_cases j <;> first
        | (exfalso; simp_all only [Fin.isValue, Fin.lt_def]; omega)
        | exact hlt01 | exact hlt12 | exact hlt23
        | exact hlt01.trans hlt12 | exact hlt12.trans hlt23
        | exact (hlt01.trans hlt12).trans hlt23
    by_cases hg20 : ∀ h, let S4 := ({0,1,2,3} : Finset (Fin 7)).image (P' h); 0 ∈ S4 ∨ S4 = {1,2,3,4}
    · exact h2 ⟨P', S', R, C, U, X', Y', Z', W', c0, deck.stable, deck.law, deck.row,
        deck.col, deck.sym, deck.ri, deck.col.injective, deck.count, deck.distinct,
        deck.move, deck.rectangle, hleft, hright, sc.xi.comp r.injective,
        sc.yi.comp col.injective, sc.zi.comp r.injective, sc.wi.comp col.injective,
        sc.ci, hfit_cov, hfit_ap, hstrict, hg20⟩
    · by_cases hg23 : ∀ h, let S4 := ({0,1,2,3} : Finset (Fin 7)).image (P' h); 0 ∈ S4 ∨ S4 = {1,2,3,4} ∨ S4 = {1,2,3,5} ∨ S4 = {1,2,3,6} ∨ S4 = {1,2,4,5}
      · exact h3 ⟨P', S', R, C, U, X', Y', Z', W', c0, deck.stable, deck.law, deck.row,
          deck.col, deck.sym, deck.ri, deck.col.injective, deck.count, deck.distinct,
          deck.move, deck.rectangle, hleft, hright, sc.xi.comp r.injective,
          sc.yi.comp col.injective, sc.zi.comp r.injective, sc.wi.comp col.injective,
          sc.ci, hfit_cov, hfit_ap, hstrict, hg20, hg23⟩
      · exact h4 ⟨P', S', R, C, U, X', Y', Z', W', c0, deck.stable, deck.law, deck.row,
          deck.col, deck.sym, deck.ri, deck.col.injective, deck.count, deck.distinct,
          deck.move, deck.rectangle, hleft, hright, sc.xi.comp r.injective,
          sc.yi.comp col.injective, sc.zi.comp r.injective, sc.wi.comp col.injective,
          sc.ci, hfit_cov, hfit_ap, hstrict, hg23⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
