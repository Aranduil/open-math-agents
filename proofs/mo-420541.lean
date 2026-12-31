import OMAStatements.S_mo_420541
import Mathlib

section
open OMA.S_mo_420541 Finset Matrix

lemma fs {R : Type} [CommRing R] (n : Nat) (f : Fin n → R) : finSum n f = ∑ j, f j := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

lemma mv {R : Type} [CommRing R] {n : Nat} (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    matVec A v = A *ᵥ v :=
  funext fun _ => fs _ _

lemma mp {R : Type} [CommRing R] {n : Nat} (A : Matrix (Fin n) (Fin n) R) (m : Nat) :
    matPow A m = A ^ m := by
  induction m with
  | zero => funext i j; simp [matPow, matId, one_apply]
  | succ m ih =>
    rw [pow_succ, ← ih]
    funext i j
    exact fs _ _

lemma jordan {R : Type} [CommRing R] {n : Nat} (v : Fin n → R) (i : Fin n) :
    matVec (jordanBlock R n) v i = if h : i.val + 1 < n then v ⟨_, h⟩ else 0 := by
  rw [matVec, fs]
  split_ifs with h
  · simp [jordanBlock, show ∀ j : Fin n, i.val + 1 = j.val ↔ ⟨_, h⟩ = j from fun _ => by rw [Fin.ext_iff]]
  · exact sum_eq_zero fun j _ => by simp [jordanBlock, show i.val + 1 ≠ j.val by omega]

def allFun {R : Type} [CommRing R] : (R × R) ⊕ R ⊕ Unit → (Fin 3 → R)
  | .inl (a,b) => ![1,a,b]
  | .inr (.inl b) => ![0,1,b]
  | .inr (.inr _) => ![0,0,1]

lemma nozero {R : Type} [CommRing R] (h : IsFieldRing R) : NoZeroDivisors R :=
  ⟨fun {a b} e => (h.2 a).imp_right fun ⟨x, hx⟩ => by
    rw [← one_mul b, ← hx, mul_comm a, mul_assoc, e, mul_zero]⟩

lemma count {q : Nat} [CommRing (Fin q)] (h1 : (1 : Fin q) ≠ 0) (P : (Fin 3 → Fin q) → Prop)
    (S : Finset ((Fin q × Fin q) ⊕ Fin q ⊕ Unit)) (hS : ∀ t, t ∈ S ↔ P (allFun t))
    {c : Nat} (hc : S.card = c) : ExactLineCount P c := by
  have hi : Function.Injective (allFun (R := Fin q)) := by
    intro a b h
    have h0 := congrFun h 0
    have h2 := congrFun h 1
    have h3 := congrFun h 2
    rcases a with ⟨x,y⟩|x|⟨⟩ <;> rcases b with ⟨x',y'⟩|x'|⟨⟩ <;>
      simp_all [allFun, Ne.symm h1]
  refine ⟨S.toList.map allFun, by simpa, S.nodup_toList.map hi, fun v => ?_⟩
  have e : ![v 0,v 1,v 2] = v := by
    funext i
    fin_cases i <;> rfl
  have hn : IsNormLine3 v ↔ ∃ t, allFun t = v := by
    constructor
    · rintro (a | ⟨a,b⟩ | ⟨a,b,c⟩)
      · exact ⟨.inl (v 1,v 2), by simpa [allFun, show v 0 = 1 from a] using e⟩
      · exact ⟨.inr (.inl (v 2)), by simpa [allFun, show v 0 = 0 from a, show v 1 = 1 from b] using e⟩
      · exact ⟨.inr (.inr ()), by
          simpa [allFun, show v 0 = 0 from a, show v 1 = 0 from b, show v 2 = 1 from c] using e⟩
    · rintro ⟨t,rfl⟩
      rcases t with ⟨a,b⟩|a|⟨⟩ <;> simp [IsNormLine3,allFun]
  simp only [hn, List.mem_map, mem_toList, hS]
  exact ⟨fun ⟨t, a, e⟩ => ⟨⟨t, e⟩, e ▸ a⟩, fun ⟨⟨t, e⟩, a⟩ => ⟨t, e ▸ a, e⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_420541.main := by
  refine ⟨fun R _ h1 hz => ⟨fun n s N V ⟨a, _, c⟩ F => ?_, fun n s N V ⟨a, b, _⟩ F v => ?_,
      fun n m N hu hn i j hij => ?_⟩,
    fun R _ h1 => ⟨fun _ _ _ => ⟨fun h => ⟨h 0, fun w => h 1 w trivial⟩, fun ⟨a, b⟩ k => match k with
      | 0 => a
      | 1 => fun v _ => b v⟩, fun n k hn => ⟨fun W h => ?_, ?_⟩⟩,
    fun q _ h => ?_, Fin.instCommRing 2, ⟨by decide, by decide⟩, rfl, rfl, rfl⟩
  · exact Fin.cases (fun v hv => (a _).2 (by simp [matVec, fs, (a v).1 hv])) (fun k v hv => c k _ (F k v hv))
  · have h : ∀ t : Fin (s+1), ∀ v, V t v → of N ^ t.val *ᵥ v = 0 := by
      refine Fin.induction (fun v hv => ?_) (fun t ih v hv => ?_)
      · rw [show v = 0 from funext ((a v).1 hv), mulVec_zero]
      · rw [Fin.val_succ, pow_succ, ← mulVec_mulVec, ← mv (of N)]
        exact ih _ (F t v hv)
    intro i
    rw [mv (matPow N s), mp N]
    exact congrFun (h (.last s) v (b v)) i
  · obtain h | rfl := (show j ≤ i from hij).lt_or_eq
    · exact hu i j h
    have : NoZeroDivisors R := ⟨hz _ _⟩
    have h := (isNilpotent_charpoly_sub_pow_of_isNilpotent (M := of N)
      ⟨m, by ext; rw [← mp]; exact hn _ _⟩).eq_zero
    rw [sub_eq_zero, charpoly_of_isUpperTriangular (of N) hu] at h
    replace h := congrArg (Polynomial.eval (N j j)) h
    rw [Polynomial.eval_prod, prod_eq_zero (mem_univ j) (by simp)] at h
    exact eq_zero_of_pow_eq_zero (by simpa using h.symm)
  · have hz := h 0 _ (h 1 1 trivial) ⟨0, by omega⟩
    rw [jordan, dif_pos (by simp; omega), jordan, dif_pos (by simp; omega)] at hz
    exact h1 hz
  · have h : ∀ m (v : Fin n → R), stdSubspace n m v → stdSubspace n m (matVec (jordanBlock R n) v) :=
      fun m v hv j hj => by
        rw [jordan]
        split_ifs
        exacts [hv _ (by simp; omega), rfl]
    exact fun i => match i with
      | 0 => fun v hv j => h 0 v (fun j _ => hv j) j (Nat.zero_le _)
      | 1 => h k
      | 2 => fun _ _ => trivial
  · have := nozero h
    have a : qBinom q 3 1 = q*q+q+1 := by simp [qBinom, pow_succ]; ring
    have b : qBinom q 2 1 = q+1 := by simp [qBinom]
    have z : ∀ v i, matVec (zeroMat3 (Fin q)) v i = 0 := by simp [matVec, fs, zeroMat3]
    have e3 : ∀ v, matVec (elemE01 (Fin q)) v = ![v 1,0,0] := fun v => by
      funext i
      fin_cases i <;> simp [matVec, fs, Fin.sum_univ_three, elemE01]
    have j3 : ∀ v, matVec (jordanBlock (Fin q) 3) v = ![v 1,v 2,0] := fun v => by
      funext i
      fin_cases i <;> simp [jordan]
    refine ⟨a, b, rfl,
      count h.1 _ univ (fun _ => iff_of_true (mem_univ _) ⟨z _, fun _ => ⟨0, by simp [z]⟩⟩) (by simp [a, add_assoc]),
      count h.1 _ univ (fun _ => iff_of_true (mem_univ _) ⟨0, by simp [z]⟩) (by simp [a, add_assoc]),
      count h.1 _ {.inl (0,0)} (fun t => ?_) rfl,
      count h.1 _ (univ.map ⟨_, (Prod.mk_right_injective 0).sumMap Sum.inr_injective⟩) (fun t => ?_) (by simp [b]),
      ⟨[], rfl, .nil, fun v => iff_of_false (by simp) fun ⟨_, hk, hi⟩ => ?_⟩,
      count h.1 _ {.inl (0,0)} (fun t => ?_) rfl⟩
    · rw [mem_singleton]
      constructor
      · rintro rfl
        exact ⟨fun i => by fin_cases i <;> simp [e3, allFun],
          fun w => ⟨w 1, fun i => by fin_cases i <;> simp [e3, allFun]⟩⟩
      · rintro ⟨hk, hi⟩
        obtain ⟨c, hc⟩ := hi 1
        have u := hc 0
        have w := hc 2
        have k := hk 0
        rcases t with ⟨x,y⟩|y|⟨⟩ <;> simp [e3, allFun, h.1] at u w k ⊢
        exact ⟨k, w.resolve_left (u ▸ h.1)⟩
    · rcases t with ⟨x,y⟩|y|⟨⟩ <;> simp [InLineFiber2, e3, allFun, Fin.forall_fin_succ, h.1]; aesop
    · obtain ⟨c, hc⟩ := hi ![0,0,1]
      have e : v 1 = 0 := by simpa [j3] using hk 0
      simpa [j3, e, h.1] using hc 1
    · rcases t with ⟨x,y⟩|y|⟨⟩ <;> simp [InLineFiber2, j3, allFun, Fin.forall_fin_succ, h.1]; aesop

end
