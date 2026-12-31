import OMAStatements.S_mo_72815
import Mathlib

-- Problem: mo-72815
-- Upstream: https://mathoverflow.net/questions/72815
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_72815
open OMA.S_mo_72815

variable {R : CommRingData} {t : R.Carrier} {N : Nat}

instance (M : RMod R) : AddCommMonoid M.Carrier :=
  { M with add_zero := fun x => (M.add_comm _ _).trans (M.zero_add x), nsmul := @nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩ }

theorem shift_val (hN : 0 < N) (k : Nat) (i : Fin N) : (cycShift hN k i).val = (i.val + k) % N := by
  induction k <;> simp [cycShift, cycNext, *, Nat.mod_eq_of_lt, Nat.add_assoc]

theorem shift_cycle (hN : 0 < N) (i : Fin N) : cycShift hN N i = i :=
  Fin.ext (by simp [shift_val, Nat.mod_eq_of_lt])

theorem next_prev (hN : 0 < N) (j : Fin N) : cycNext hN (cycShift hN (N-1) j) = j :=
  (congrArg (cycShift hN · j) (Nat.sub_add_cancel hN)).trans (shift_cycle hN j)

theorem next_bij (hN : 0 < N) : Function.Bijective (cycNext hN) :=
  Finite.surjective_iff_bijective.1 fun j => ⟨_, next_prev hN j⟩

variable {hN : 0 < N}

def makeU (E : Fin N → RMod R) (a : ∀ i, RModHom R (E i) (E (cycNext hN i))) :
    RModHom R (directSum E) (directSum E) :=
  let c (i y) (h : cycNext hN i = y) : RModHom R (E i) (E y) := h ▸ a i
  let b j := c _ j (next_prev hN j)
  ⟨fun s j => (b j).toFun (s _), funext fun j => (b j).map_zero,
    fun _ _ => funext fun j => (b j).map_add _ _, fun _ _ => funext fun j => (b j).map_smul _ _⟩

theorem makeU_next (E : Fin N → RMod R) (a : ∀ i, RModHom R (E i) (E (cycNext hN i)))
    (s : (directSum E).Carrier) (i : Fin N) : (makeU E a).toFun s (cycNext hN i) = (a i).toFun (s i) := by
  have aux : ∀ j (h : cycNext hN j = cycNext hN i),
      (h ▸ a j : RModHom R (E j) (E (cycNext hN i))).toFun (s j) = (a i).toFun (s i) := by
    intro j h
    cases (next_bij hN).1 h
    rfl
  exact aux _ (next_prev hN _)

theorem iter_cycle (E : Fin N → RMod R) (a : ∀ i, RModHom R (E i) (E (cycNext hN i)))
    (u : (directSum E).Carrier → (directSum E).Carrier)
    (hu : ∀ s i, u s (cycNext hN i) = (a i).toFun (s i))
    (i : Fin N) (s : (directSum E).Carrier) (h : cycShift hN N i = i) :
    h ▸ parIter hN E a N i (s i) = iterFun u N s i := by
  have e : ∀ k, iterFun u k s (cycShift hN k i) = parIter hN E a k i (s i) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (hu _ _).trans (congrArg _ ih)
  rw [← e]
  exact eq_of_heq ((eqRec_heq _ _).trans (congr_arg_heq _ h))

def fromPar (P : ParObj R t hN) : OrbObj R t hN where
  piece := P.piece
  uOp := makeU P.piece P.trans
  uOp_deg1 i x j h := by
    obtain ⟨m, rfl⟩ := (next_bij hN).2 j
    exact (makeU_next ..).trans <|
      (congrArg (P.trans m).toFun (dif_neg fun e : i = m => h (e ▸ rfl))).trans (P.trans m).map_zero
  uOp_pow_N s := funext fun i =>
    (iter_cycle _ _ _ (makeU_next _ _) i s (shift_cycle hN i)).symm.trans (P.cycle_eq_t ..)

def getA (A : OrbObj R t hN) (i : Fin N) : RModHom R (A.piece i) (A.piece (cycNext hN i)) where
  toFun x := A.uOp.toFun (Pi.single i x) (cycNext hN i)
  map_zero := (congrArg (A.uOp.toFun · _) (Pi.single_zero i)).trans (congrFun A.uOp.map_zero _)
  map_add x y := (congrArg (A.uOp.toFun · _) (Pi.single_add i x y)).trans (congrFun (A.uOp.map_add _ _) _)
  map_smul r x := (congrArg (A.uOp.toFun · _) (Pi.single_op (fun j : Fin N => (A.piece j).smul r)
    (fun j => (A.piece j).smul_zero r) i x)).trans (congrFun (A.uOp.map_smul _ _) _)

theorem getA_eval (A : OrbObj R t hN) (s : ∀ j, (A.piece j).Carrier) (i : Fin N) :
    A.uOp.toFun s (cycNext hN i) = (getA A i).toFun (s i) := by
  induction s using Pi.single_induction with
  | zero => exact (congrFun A.uOp.map_zero _).trans (getA A i).map_zero.symm
  | add f g hf hg =>
    exact (congrFun (A.uOp.map_add f g) _).trans <|
      (congrArg₂ (A.piece _).add hf hg).trans ((getA A i).map_add _ _).symm
  | single j m =>
    by_cases h : j = i
    · subst h; rw [Pi.single_eq_same]; rfl
    · have e : embed A.piece j m = Pi.single j m := funext fun l => by
        unfold embed
        split
        · subst l; rw [Pi.single_eq_same]
        · exact (Pi.single_eq_of_ne (M := fun k => (A.piece k).Carrier) (Ne.symm ‹_›) m).symm
      rw [Pi.single_eq_of_ne (Ne.symm h), ← e]
      exact (A.uOp_deg1 _ _ _ fun c => h ((next_bij hN).1 c).symm).trans (getA A i).map_zero.symm

theorem getA_fromPar (P : ParObj R t hN) (i : Fin N) (x : (P.piece i).Carrier) :
    (getA (fromPar P) i).toFun x = (P.trans i).toFun x :=
  (makeU_next P.piece P.trans _ i).trans (congrArg _ (Pi.single_eq_same (M := fun k => (P.piece k).Carrier) i x))

def fromOrb (A : OrbObj R t hN) : ParObj R t hN where
  piece := A.piece
  trans := getA A
  cycle_eq_t i x h := by
    have := (iter_cycle _ _ _ (getA_eval A) i (Pi.single i x) h).trans (congrFun (A.uOp_pow_N _) i)
    rwa [Pi.single_eq_same] at this

theorem hom_ext {M L : RMod R} {f g : RModHom R M L} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem fromOrb_fromPar (P : ParObj R t hN) : fromOrb (fromPar P) = P := by
  have h : getA (fromPar P) = P.trans := funext fun i => hom_ext <| funext (getA_fromPar P i)
  cases P
  simp only [fromOrb, h]
  rfl

theorem fromPar_fromOrb (A : OrbObj R t hN) : fromPar (fromOrb A) = A := by
  have h : makeU A.piece (getA A) = A.uOp := hom_ext <| funext fun s => funext fun j => by
    obtain ⟨m, rfl⟩ := (next_bij hN).2 j
    exact (makeU_next ..).trans (getA_eval A s m).symm
  cases A
  simp only [fromPar, fromOrb, h]

def mapPar {P Q : ParObj R t hN} (f : ParHom P Q) : OrbHom (fromPar P) (fromPar Q) where
  comp := f.comp
  comm_u s j := by
    obtain ⟨m, rfl⟩ := (next_bij hN).2 j
    exact (congrArg _ (makeU_next _ _ _ _)).trans <|
      (f.comm _ _).trans (makeU_next Q.piece Q.trans (fun i => (f.comp i).toFun (s i)) m).symm

def mapOrb {A B : OrbObj R t hN} (f : OrbHom A B) : ParHom (fromOrb A) (fromOrb B) where
  comp := f.comp
  comm i x := (f.comm_u _ _).trans <| (getA_eval B _ i).trans <|
    congrArg ((getA B i).toFun ∘ (f.comp i).toFun) (Pi.single_eq_same (M := fun k => (A.piece k).Carrier) i x)

def liftOrb {P Q : ParObj R t hN} (f : OrbHom (fromPar P) (fromPar Q)) : ParHom P Q where
  comp := f.comp
  comm i x := (congrArg _ (getA_fromPar P i x)).symm.trans <| ((mapOrb f).comm i x).trans (getA_fromPar Q i _)

def twistA (E : RMod R) (k i : Fin N) : RModHom R E E := by
  refine ⟨fun x => if i = k then E.smul t x else x, ?_, ?_, ?_⟩ <;> intros <;> split <;>
    simp only [E.smul_zero, E.smul_add, ← E.mul_smul, R.mul_comm]

theorem twist_iter (E : RMod R) (k i : Fin N) (x : E.Carrier) (l : Nat) (hl : l ≤ N) :
    parIter hN (fun _ => E) (twistA (t := t) E k) l i x =
      if ∃ m < l, cycShift hN m i = k then E.smul t x else x := by
  induction l with
  | zero => simp [parIter]
  | succ l ih =>
    rw [parIter, ih (by omega)]
    simp only [twistA, Nat.exists_lt_succ_right]
    by_cases h : cycShift hN l i = k
    · have : ¬∃ m < l, cycShift hN m i = k := fun ⟨m, hm, he⟩ => by
        have := congrArg Fin.val (he.trans h.symm)
        rw [shift_val, shift_val] at this
        exact hm.ne (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ this) (by omega) hl)
      simp [h, this]
    · simp [h]

def twist (E : RMod R) (k : Fin N) : ParObj R t hN where
  piece _ := E
  trans := twistA (t := t) E k
  cycle_eq_t i x h := by
    have he : ∃ m < N, cycShift hN m i = k :=
      ⟨(k.val + N - i.val) % N, Nat.mod_lt _ hN, Fin.ext (by
        rw [shift_val, Nat.add_mod_mod, Nat.add_sub_cancel' (by omega), Nat.add_mod_right,
          Nat.mod_eq_of_lt k.2])⟩
    rw [eq_rec_constant, twist_iter E k i x N le_rfl, if_pos he]

theorem twist_action (E : RMod R) (s : Fin N → E.Carrier) (j : Fin N) :
    (fromPar (twist (hN := hN) (t := t) E ⟨N-1, by omega⟩)).uOp.toFun s j =
      if j.val = 0 then E.smul t (s ⟨N-1, by omega⟩) else s ⟨j.val-1, by omega⟩ := by
  obtain ⟨i, rfl⟩ := (next_bij hN).2 j
  refine (makeU_next (fun _ => E) (twistA (t := t) E ⟨N-1, by omega⟩) s i).trans ?_
  rcases eq_or_ne (i.val + 1) N with h | h
  · rw [show i = ⟨N-1, Nat.sub_lt hN one_pos⟩ from Fin.ext (by dsimp; omega)]
    simp [twistA, cycNext, show N-1+1 = N by omega]
  · have h' : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    simp [twistA, cycNext, h', Fin.ext_iff, show i.val ≠ N - 1 by omega]

end OMA.Aux_mo_72815

theorem OMA.solution : type_of% @OMA.S_mo_72815.main := by
  open OMA.Aux_mo_72815 in
  exact fun R t N hN => ⟨⟨fromPar, fromOrb, mapPar, mapOrb, fromOrb_fromPar, fromPar_fromOrb, fun _ => rfl,
    fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ h => congrArg liftOrb h,
    fun _ _ f => ⟨liftOrb f, rfl⟩⟩, fun E => ⟨fromPar (twist E ⟨N-1, by omega⟩), rfl, twist_action E⟩,
    fun E k => ⟨twist E k, rfl, fun _ _ => rfl⟩⟩
