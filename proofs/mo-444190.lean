import OMAStatements.S_mo_444190
import Mathlib

section
open OMA.S_mo_444190

namespace OMA.P_mo_444190

variable {K : CommRingData} (A : AlgData K)

lemma mapSum (g : A.A → A.A) (hz : g A.zero = A.zero)
    (ha : ∀ x y, g (A.add x y) = A.add (g x) (g y)) {n : Nat} (f : Fin n → A.A) :
    g (finSum A.zero A.add f) = finSum A.zero A.add (fun k => g (f k)) := by
  induction n <;> simp [finSum, *]

lemma sumAdd {n : Nat} (f g : Fin n → A.A) :
    finSum A.zero A.add (fun k => A.add (f k) (g k)) =
    A.add (finSum A.zero A.add f) (finSum A.zero A.add g) := by
  induction n <;> simp only [finSum, A.zero_add, A.add_assoc, *]
  rw [← A.add_assoc (g _), A.add_comm (g _), A.add_assoc]

lemma sumZero (n : Nat) : finSum A.zero A.add (fun _ : Fin n => A.zero) = A.zero := by
  induction n <;> simp [finSum, A.zero_add, *]

lemma swapSum {n m : Nat} (f : Fin n → Fin m → A.A) :
    finSum A.zero A.add (fun a => finSum A.zero A.add (f a)) =
    finSum A.zero A.add (fun b => finSum A.zero A.add (fun a => f a b)) := by
  induction n <;> simp [finSum, sumZero, sumAdd, *]

lemma revRev {n i : Nat} (I : Fin i → Fin n) : finRev (finRev I) = I := by
  funext k
  grind [finRev]

lemma phiPhi {n i : Nat} (f : TensorTerm A n i) : phiMap A n i (phiMap A n i f) = f := by
  funext J
  simp [phiMap, revRev]

lemma consEval {n i : Nat} (r : Fin n) (I : Fin i → Fin n) (k : Fin (i+1)) :
    finCons r I k = if h : k.val = 0 then r else I ⟨k.val-1, by omega⟩ := by
  obtain ⟨_ | k, hk⟩ := k <;> rfl

lemma revSnoc {n i : Nat} (J : Fin i → Fin n) (r : Fin n) :
    finRev (finSnoc J r) = finCons r (finRev J) := by
  funext k
  grind [finRev, finSnoc, consEval]

lemma revSplice {n i j : Nat} (h : j+2 ≤ i) (p : Fin j → Fin n)
    (s : Fin (i-j-2) → Fin n) (a b : Fin n) :
    finRev (splice2 j h p a b s) =
    splice2 (i-j-2) (by omega) (finRev s) b a
      (fun k => p ⟨j-1-k, by omega⟩) := by
  funext k
  grind [finRev, splice2]

lemma consSplice {n i j : Nat} (h : j+2 ≤ i) (r a b : Fin n)
    (p : Fin j → Fin n) (s : Fin (i-j-2) → Fin n) :
    finCons r (splice2 j h p a b s) =
    splice2 (j+1) (by omega) (finCons r p) a b (fun k => s ⟨k, by omega⟩) := by
  funext k
  grind [splice2, consEval]

lemma consCons {n i : Nat} (a b : Fin n) (I : Fin i → Fin n) :
    finCons a (finCons b I) =
    splice2 0 (by omega) Fin.elim0 a b (fun k => I ⟨k, by omega⟩) := by
  funext k
  grind [splice2, consEval]

lemma intertwine {n i : Nat} (x : Fin n → A.A) (T : TensorTerm A n (i+1)) :
    phiMap A n i (diff1 A x T) = diff2 A x (phiMap A n (i+1) T) := by
  funext J
  simp [phiMap, diff1, diff2, revSnoc]

lemma correspondence {n i : Nat} (Q : (Fin n → Fin n → K.R) → Prop)
    (T : TensorTerm A n i) : InKoszul1 A Q i T ↔ InKoszul2 A Q i (phiMap A n i T) := by
  constructor <;> intro H j hj p s w hw
  · simp only [phiMap, revSplice]
    rw [swapSum A]
    exact H _ (by omega) _ _ w hw
  · simpa only [phiMap, ← revSplice hj p s, revRev] using (swapSum A _).symm.trans
      (H (i-j-2) (by omega) (finRev s) (fun k => p ⟨j-1-k, by omega⟩) w hw)

lemma closed {n i : Nat} (x : Fin n → A.A) (Q : (Fin n → Fin n → K.R) → Prop)
    (T : TensorTerm A n (i+1)) (H : InKoszul1 A Q (i+1) T) :
    InKoszul1 A Q i (diff1 A x T) := by
  intro j hj p s w hw
  simp only [diff1, mapSum A _ (A.smul_zero _) (A.smul_add _), ← A.smul_mul_left]
  rw [funext fun a : Fin n => swapSum A _, swapSum A]
  have E (r : Fin n) := congrArg (A.mul · (x r))
    (H (j+1) (by omega) (finCons r p) (fun k => s ⟨k, by omega⟩) w hw)
  simp only [mapSum A (A.mul · _) (A.zero_mul _) (A.right_distrib · · _), A.zero_mul] at E
  simp only [consSplice, E, sumZero]

lemma square {n i : Nat} (x : Fin n → A.A) (Q : (Fin n → Fin n → K.R) → Prop)
    (V : VanishesOnRel A x Q) (T : TensorTerm A n (i+2)) (H : InKoszul1 A Q (i+2) T) :
    diff1 A x (diff1 A x T) = fun _ => A.zero := by
  funext I
  simp only [diff1, mapSum A (A.mul · _) (A.zero_mul _) (A.right_distrib · · _), A.mul_assoc]
  rw [swapSum A]
  apply V
  intro w hw
  simp only [consCons]
  exact H _ (by omega) _ _ w hw

end OMA.P_mo_444190

open OMA.P_mo_444190

theorem OMA.solution : type_of% @OMA.S_mo_444190.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K A n x
    refine ⟨fun i => ⟨⟨_, _, phiPhi A, phiPhi A⟩, fun _ => rfl, fun _ _ => rfl⟩,
      fun _ => intertwine A x, ?_, ?_⟩
    all_goals
      intro i a T
      funext J
      simp only [diff1, diff2, leftAct, A.mul_assoc, mapSum A (A.mul _) (A.mul_zero _) (A.left_distrib _)]
  · intro K A n x Q
    refine ⟨fun _ => correspondence A Q, fun _ => closed A x Q, fun i f hf => ?_⟩
    have h := (correspondence A Q _).mp (closed A x Q _
      ((correspondence A Q (phiMap A n (i+1) f)).mpr (by rwa [phiPhi])))
    rwa [intertwine, phiPhi] at h
  · intro K A n x Q V
    refine ⟨fun _ => square A x Q V, fun i f hf => ?_⟩
    have h := congrArg (phiMap A n i) (square A x Q V _
      ((correspondence A Q (phiMap A n (i+2) f)).mpr (by rwa [phiPhi])))
    rwa [intertwine, intertwine, phiPhi] at h
  · refine ⟨⟨ℤ, 0, 1, (· + ·), (- ·), (· * ·), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨ℤ, 0, 1, (· + ·), (- ·), (· * ·), (· * ·), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      2, fun k => if k = 0 then 1 else 0, fun w => w = fun a b => if a = 0 ∧ b = 0 then 1 else 0,
      fun I => if I 0 = 0 ∧ I 1 = 1 then 1 else 0, fun M h => by simpa [finSum] using h _ rfl,
      fun j hj p s w hw => by cases (by omega : j = 0); simp [finSum, hw, splice2], ?_, ?_, ?_, ?_⟩
    all_goals first | decide | (intros; ring)

end
