import OMAReductions.R_surjective_ca_dense_periodic_R1_H2_R1
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Int.DivMod

-- Credit: @mikkolaaks0
-- Source: https://math.umd.edu/~mboyle/papers/18nov2006.pdf
-- Background: Acerbi, Dennunzio and Formenti, Shifting and Lifting of Cellular Automata.
-- Source: https://researchportal.helsinki.fi/en/publications/shifting-and-lifting-of-cellular-automata/
-- Credit: @qixingyiguan for the counting target and the finite-map repetition
-- argument used in reductions/surjective-ca-dense-periodic.R1.H2.R1.H1.R1.lean.

/-!
Only one prescribed letter for a two-input rule remains in H1. Its premise
checks output paths of one fixed finite length. Letters already on cycles
of the diagonal map need no such input. H2, proved below, turns time
periods into spatial periods by a finite register of two time columns.

Take K at least the window length and twice the radius. After a drift by
K+r, each new K-block reads the following two K-blocks. Temporal return
for a single letter gives the requested word, and the column argument
lets us cancel the drift. Finally all words get the same return time.
-/

namespace OMA.R_surjective_ca_dense_periodic_R1_H2_R1_H1_R2

open Function

/-- Single-letter return in a strictly one-sided rule, only off diagonal cycles.
The cover test is necessary for surjectivity. -/
def H1 : Prop :=
  ∀ (A : Type) [Fintype A] (h : A → A → A),
    let L := 2 ^ Fintype.card A
    (∀ w : Fin L → A, ∃ u : Fin (L+1) → A, ∀ i, h (u i.castSucc) (u i.succ) = w i) →
    ∀ b : A, (∀ p : ℕ, 0 < p → (fun a => h a a)^[p] b ≠ b) →
      let G := fun (y : ℤ → A) (i : ℤ) => h (y (i+1)) (y (i+2))
      ∃ (y : ℤ → A) (p : ℕ), 0 < p ∧ G^[p] y = y ∧ y 0 = b

/-- Every temporal periodic point of this particular geometry is spatially periodic. -/
def H2 : Prop :=
  ∀ (A : Type) [Fintype A] (h : A → A → A),
    let G := fun (y : ℤ → A) (i : ℤ) => h (y (i+1)) (y (i+2))
    ∀ (y : ℤ → A) (p : ℕ), 0 < p → G^[p] y = y →
      ∃ d : ℕ, 0 < d ∧ ∀ i : ℤ, y (i+d) = y i

/-- A two-sided trajectory of a finite map, indexed in reverse time. -/
lemma reverseOrbit {B : Type} [Finite B] (T : B → B) (s : ℤ → B)
    (step : ∀ i, T (s (i+1)) = s i) :
    ∃ d : ℕ, 0 < d ∧ ∀ i : ℤ, s (i+d) = s i := by
  have back (a : ℕ) (i : ℤ) : T^[a] (s (i+a)) = s i := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.cast_succ, ← add_assoc, iterate_succ_apply, step, ih]
  obtain ⟨b,c,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun j : ℕ => T^[j])
  have pair : ∃ a b : ℕ, a < b ∧ T^[a] = T^[b] := by
    rcases lt_or_gt_of_ne hne with e|e
    · exact ⟨b,c,e,he⟩
    · exact ⟨c,b,e,he.symm⟩
  obtain ⟨a,k,hak,eq⟩ := pair
  refine ⟨k-a,by omega,fun i => ?_⟩
  rw [← back a (i + ((k-a : ℕ) : ℤ)),eq,
    show i + ((k-a : ℕ) : ℤ) + (a : ℤ) = i+k by omega,back]

theorem columns : H2 := by
  intro A _ h G y p hp ret
  let prev (t : Fin p) : Fin p :=
    if t.val = 0 then ⟨p-1,by omega⟩ else ⟨t.val-1,by omega⟩
  let col (i : ℤ) (t : Fin p) := G^[t.val] y i
  let s := fun (i : ℤ) => (col i, col (i+1))
  let T := fun (z : (Fin p → A) × (Fin p → A)) =>
    (fun t => h (z.1 (prev t)) (z.2 (prev t)), z.1)
  have step (i : ℤ) : T (s (i+1)) = s i := by
    refine Prod.ext ?_ rfl
    funext t
    change h (G^[(prev t).val] y (i+1)) (G^[(prev t).val] y (i+1+1)) = G^[t.val] y i
    rw [show i+1+1=i+2 by omega]
    change G (G^[(prev t).val] y) i = G^[t.val] y i
    rw [← iterate_succ_apply' G (prev t).val y]
    by_cases hz : t.val = 0
    · have hprev : (prev t).val.succ = p := by simp [prev,hz]; omega
      rw [hprev,hz,ret,iterate_zero_apply]
    have hprev : (prev t).val.succ = t.val := by simp [prev,hz]; omega
    rw [hprev]
  obtain ⟨d,hd,per⟩ := reverseOrbit T s step
  exact ⟨d,hd,fun i => congrFun (congrArg Prod.fst (per i)) ⟨0,hp⟩⟩

/-- Surjectivity supplies paths of each length, by restriction of a global preimage. -/
lemma pathCover {A : Type} (h : A → A → A)
    (sur : Surjective (fun (y : ℤ → A) (i : ℤ) => h (y (i+1)) (y (i+2))))
    (b : A) (L : ℕ) (w : Fin L → A) :
    ∃ u : Fin (L+1) → A, ∀ i, h (u i.castSucc) (u i.succ) = w i := by
  let z := fun i : ℤ => if hi : i.toNat < L then w ⟨i.toNat,hi⟩ else b
  obtain ⟨y,hy⟩ := sur z
  refine ⟨fun i => y (i.val+1),fun i => ?_⟩
  have hw : z i.val = w i := by simp [z,i.isLt]
  have e := (congrFun hy i.val).trans hw
  change h (y (i.val+1)) (y ((i.succ.val : ℤ)+1)) = w i
  rw [show (i.succ.val : ℤ)+1 = i.val+2 by rw [Fin.val_succ]; omega]
  exact e

lemma letter {A : Type} [Fintype A] (one : H1) (h : A → A → A)
    (sur : Surjective (fun (y : ℤ → A) (i : ℤ) => h (y (i+1)) (y (i+2)))) (b : A) :
    let G := fun (y : ℤ → A) (i : ℤ) => h (y (i+1)) (y (i+2))
    ∃ (y : ℤ → A) (p : ℕ), 0 < p ∧ G^[p] y = y ∧ y 0 = b := by
  intro G
  by_cases cycle : ∃ p : ℕ, 0 < p ∧ (fun a => h a a)^[p] b = b
  · obtain ⟨p,hp,e⟩ := cycle
    let C := fun (a : A) (_ : ℤ) => a
    have sc : Semiconj C (fun a => h a a) G := fun _ => rfl
    exact ⟨C b,p,hp,((sc.iterate_right p) b).symm.trans (congrArg C e),rfl⟩
  apply one A h (pathCover h sur b _) b
  exact fun p hp e => cycle ⟨p,hp,e⟩

/-- Nonoverlapping K-blocks indexed on all integers, including negative sites. -/
lemma blocks {A : Type} (K : ℕ) (hk : 0 < K) :
    Bijective (fun (x : ℤ → A) (i : ℤ) (j : Fin K) => x (j.val + i * (K : ℤ))) := by
  let E := fun (x : ℤ → A) (i : ℤ) (j : Fin K) => x (j.val + i * (K : ℤ))
  have pos : 0 < (K : ℤ) := by omega
  have rem (i : ℤ) : 0 ≤ i % K ∧ i % K < K :=
    ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩
  let D := fun (y : ℤ → Fin K → A) (i : ℤ) =>
    y (i/K) ⟨(i%K).toNat, by have := rem i; omega⟩
  have left : LeftInverse D E := by
    intro x
    funext i
    change x (((i % K).toNat : ℤ) + i / K * K) = x i
    rw [Int.toNat_of_nonneg (rem i).1, add_comm, Int.ediv_mul_add_emod]
  refine ⟨left.injective, fun y => ⟨D y, ?_⟩⟩
  funext i j
  change D y (j.val + i*(K : ℤ)) = y i j
  have hl : 0 ≤ (j.val : ℤ) := by omega
  have hu : (j.val : ℤ) < K := by omega
  have div : ((j.val : ℤ) + i*K) / K = i := by
    rw [Int.add_mul_ediv_right _ _ pos.ne',Int.ediv_eq_zero_of_lt hl hu,zero_add]
  have mod : ((j.val : ℤ) + i*K) % K = j.val := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hl hu]
  unfold D
  rw [div]
  apply congrArg (y i)
  apply Fin.ext
  change (((j.val : ℤ) + i*K) % K).toNat = j.val
  rw [mod,Int.toNat_natCast]

/-- Transfer a temporal return of the shifted automaton back, given a block
period. Multiplying the time by K*d works for any drift speed. -/
lemma removeDrift {A : Type} (F : (ℤ → A) → (ℤ → A)) (K V d p : ℕ)
    (x : ℤ → A) (comm : Function.Commute F (fun y i => y (i+(V : ℤ))))
    (period : ∀ i : ℤ, ∀ j : Fin K, x (j.val + (i+d)*(K : ℤ)) = x (j.val + i*(K : ℤ)))
    (hk : 0 < K) (ret : IsPeriodicPt (F ∘ (fun y i => y (i+(V : ℤ)))) p x) :
    IsPeriodicPt F (p*(K*d)) x := by
  let S := fun (y : ℤ → A) i => y (i+(V : ℤ))
  have sp (a : ℤ) : x (a+((K*d : ℕ) : ℤ)) = x a := by
    have pos : (0 : ℤ) < K := by omega
    let j : Fin K := ⟨(a%K).toNat,by
      have := Int.emod_nonneg a pos.ne'
      have := Int.emod_lt_of_pos a pos
      omega⟩
    have eq : (j.val : ℤ) + (a/K)*(K : ℤ) = a := by
      dsimp [j]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'), add_comm, Int.ediv_mul_add_emod]
    have h := period (a/K) j
    rw [add_mul,← add_assoc,eq,mul_comm (d : ℤ)] at h
    simpa only [Nat.cast_mul] using h
  have move (t : ℕ) (i : ℤ) : S^[t] x i = x (i + t * (V : ℤ)) := by
    induction t generalizing i with
    | zero => simp
    | succ t ih =>
      rw [iterate_succ_apply']
      change S^[t] x (i+V) = _
      rw [ih]
      congr 1
      push_cast
      ring
  have whole (b : ℕ) (i : ℤ) : x (i + b * ((K*d : ℕ) : ℤ)) = x i := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,sp,ih]
  have sp' : IsPeriodicPt S (K*d) x := by
    apply funext
    intro i
    rw [move, mul_comm,whole]
  exact IsPeriodicPt.left_of_comp comm (ret.mul_const _) (sp'.const_mul _)

/-- Recode the rule into two inputs by using a forward drift of K+r sites. -/
lemma wordReturn (one : H1) (spatial : H2)
    (n r : ℕ) (F : (ℤ → Fin n) → ℤ → Fin n)
    (f : (Fin (2*r+1) → Fin n) → Fin n)
    (rule : ∀ x i, F x i = f (fun j => x (i - r + j))) (sur : Surjective F)
    (m : ℕ) (w : Fin (2*m+1) → Fin n) :
    ∃ (x : ℤ → Fin n) (p : ℕ), 0 < p ∧ F^[p] x = x ∧ ∀ t, w t = x t.val := by
  let K := 2*r + (2*m+1)
  have hk : 0 < K := by unfold K; omega
  have large : 2*r < K := by unfold K; omega
  have long : 2*m+1 ≤ K := by unfold K; omega
  let A := Fin K → Fin n
  let E := fun (x : ℤ → Fin n) (i : ℤ) (j : Fin K) => x (j.val + i * (K : ℤ))
  have eb : Bijective E := blocks K hk
  let V := K+r
  let S := fun (x : ℤ → Fin n) (i : ℤ) => x (i+(V : ℤ))
  have onto : Surjective S := by
    intro x
    exact ⟨fun i => x (i-V),funext fun i => by simp [S]⟩
  have comm : Function.Commute F S := by
    intro x
    funext i
    change F (S x) i = F x (i+V)
    rw [rule,rule]
    congr 1
    funext t
    unfold S
    congr 1
    omega
  let h (a b : A) (j : Fin K) := f (fun t =>
    if hlt : j.val+t.val < K then a ⟨j.val+t.val,hlt⟩
    else b ⟨j.val+t.val-K,by omega⟩)
  let G := fun (z : ℤ → A) (i : ℤ) => h (z (i+1)) (z (i+2))
  have sem : Semiconj E (F ∘ S) G := by
    intro x
    funext i j
    change F (S x) (j.val + i * (K : ℤ)) = h (E x (i+1)) (E x (i+2)) j
    rw [rule]
    unfold h
    congr 1
    funext t
    dsimp only [S,E]
    split
    · congr 1
      unfold V
      push_cast
      ring
    · congr 1
      rw [Nat.cast_sub (by omega : K ≤ j.val + t.val)]
      unfold V
      push_cast
      ring
  have gs : Surjective G := by
    intro z
    obtain ⟨x,hx⟩ := eb.2 z
    obtain ⟨y,hy⟩ := (sur.comp onto) x
    exact ⟨E y, (sem y).symm.trans ((congrArg E hy).trans hx)⟩
  let b : A := fun j => if hj : j.val < 2*m+1 then w ⟨j.val,hj⟩ else w ⟨0,by omega⟩
  obtain ⟨y,p,hp,ret,first⟩ := letter one h gs b
  obtain ⟨d,hd,per⟩ := spatial A h y p hp ret
  obtain ⟨x,rfl⟩ := eb.2 y
  have px : IsPeriodicPt (F ∘ S) p x := eb.1 (((sem.iterate_right p) x).trans ret)
  have fin := removeDrift F K V d p x comm (fun i j => congrFun (per i) j) hk px
  refine ⟨x,_, Nat.mul_pos hp (Nat.mul_pos hk hd),fin,?_⟩
  intro t
  have read := congrFun first (Fin.castLE long t)
  simpa [E,b,show t.val ≤ 2*m by omega] using read.symm

theorem main : H1 → H2 → OMA.R_surjective_ca_dense_periodic_R1_H2_R1.H1 := by
  classical
  rintro one spatial n F hn ⟨r,f,_,rule⟩ sur _ m
  let W := Fin (2*m+1) → Fin n
  choose x p hp fixed read using wordReturn one spatial n r F f rule sur m
  let P := ∏ w : W, p w
  have pos : 0 < P := Finset.prod_pos fun w _ => hp w
  have allFix (w : W) : F^[P] (x w) = x w :=
    IsPeriodicPt.trans_dvd (show IsPeriodicPt F (p w) (x w) from fixed w)
      (Finset.dvd_prod_of_mem p (Finset.mem_univ _))
  let e := (Fintype.equivFin W).symm
  refine ⟨P,1,m,fun _ => m,pos,fun _ => by simp,?_⟩
  intro N
  refine ⟨Fintype.card W,fun a _ => e a,?_,?_,?_⟩
  · have nz : 0 < n^(2*m+1) := pow_pos (by omega) _
    unfold W
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one]
    omega
  · intro a b h
    exact e.injective (congrFun h 0)
  · intro a
    refine ⟨x (e a),fun i _ => congrFun (allFix _) i,fun j t => ?_⟩
    change e a t = x (e a) ((m : ℤ) + (t.val - (m : ℤ)))
    rw [read (e a) t]
    congr 1
    omega

end OMA.R_surjective_ca_dense_periodic_R1_H2_R1_H1_R2
