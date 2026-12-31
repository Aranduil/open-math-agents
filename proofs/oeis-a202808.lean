import OMAStatements.S_oeis_a202808
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
open OMA.S_oeis_a202808 Matrix PowerSeries

-- Certify every entry of the first fourteen vectors against a single
-- row transfer. Subsequent differences obey this same transfer.
def transition : Matrix Row Row ℤ := fun i j => if follows i j then 1 else 0

def v (n : ℕ) (r : Row) : ℤ := (gridFrom n r).card

lemma step (n : ℕ) : v (n+1) = transition *ᵥ v n := by
  funext r
  change ((gridFrom (n+1) r).card : ℤ) = _
  rw [gridFrom, Finset.card_map,Finset.card_sigma,Nat.cast_sum,Finset.sum_filter]
  simp only [Matrix.mulVec,dotProduct,transition,ite_mul,one_mul,zero_mul,v]

lemma value (n : ℕ) : a (n+1) = v n 0 := rfl

def table : Fin 14 → Row → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![10, 14, 14, 14, 17, 14, 14, 14, 10, 9, 12, 11, 11, 12, 9, 8, 7, 4, 6, 7, 6, 5, 5, 3, 3, 2, 1],
    ![121, 169, 157, 154, 168, 115, 117, 95, 50, 81, 99, 77, 79, 71, 40, 37, 25, 10, 32, 31, 20, 18, 14, 6, 6, 3, 1],
    ![1177, 1445, 1151, 1174, 1088, 609, 635, 426, 175, 525, 543, 349, 373, 281, 125, 119, 65, 20, 121, 98, 50, 47, 30, 10, 10, 4, 1],
    ![8232, 8818, 6024, 6388, 5134, 2404, 2555, 1460, 490, 2456, 2201, 1194, 1319, 859, 315, 305, 140, 35, 356, 249, 105, 101, 55, 15, 15, 5, 1],
    ![43483, 41417, 24665, 26981, 19242, 7727, 8324, 4149, 1176, 9040, 7199, 3373, 3819, 2199, 686, 671, 266, 56, 881, 545, 196, 191, 91, 21, 21, 6, 1],
    ![185051, 159561, 84181, 94341, 60735, 21347, 23215, 10274, 2520, 27918, 20117, 8295, 9566, 4949, 1344, 1323, 462, 84, 1925, 1071, 336, 330, 140, 28, 28, 7, 1],
    ![666610, 527495, 249875, 285406, 167949, 52503, 57483, 22896, 4950, 75494, 49858, 18362, 21474, 10102, 2430, 2402, 750, 120, 3830, 1940, 540, 533, 204, 36, 36, 8, 1],
    ![2105474, 1544667, 664192, 770232, 418206, 117768, 129570, 46947, 9075, 183995, 112425, 37419, 44241, 19101, 4125, 4089, 1155, 165, 7083, 3297, 825, 817, 285, 45, 45, 9, 1],
    ![5980085, 4099143, 1614274, 1895190, 956428, 245113, 270655, 89980, 15730, 412467, 234862, 71323, 85063, 33958, 6655, 6610, 1705, 220, 12352, 5323, 1210, 1201, 385, 55, 55, 10, 1],
    ![15560519, 10026131, 3642926, 4320525, 2038553, 479468, 530882, 163097, 26026, 863159, 460647, 128645, 154517, 57387, 10296, 10241, 2431, 286, 20526, 8239, 1716, 1706, 506, 66, 66, 11, 1],
    ![37618385, 22894702, 7722925, 9237592, 4094883, 890110, 987636, 282074, 41405, 1705067, 856857, 221519, 267631, 92951, 15379, 15313, 3367, 364, 32759, 12310, 2366, 2355, 650, 78, 78, 12, 1],
    ![85418437, 49299016, 15520805, 18699057, 7819565, 1580241, 1756274, 468702, 63700, 3206762, 1523457, 366652, 445159, 145223, 22295, 22217, 4550, 455, 50518, 17849, 3185, 3173, 819, 91, 91, 13, 1],
    ![183739050, 100899280, 29783625, 36104849, 14293579, 2699152, 3003755, 752363, 95200, 5781010, 2605097, 586509, 715079, 219961, 31500, 31409, 6020, 560, 75635, 25221, 4200, 4187, 1015, 105, 105, 14, 1]]

lemma advance : ∀ k : Fin 13, ∀ i : Row,
    table k.succ i = (transition *ᵥ table k.castSucc) i := by
  intro k
  fin_cases k <;> decide +kernel

lemma tab (n) (h : n<14) : v n = table ⟨n,h⟩ := by
  induction n with
  | zero =>
    funext i
    simp only [v,gridFrom,Finset.card_singleton,Nat.cast_one]
    exact (show ∀ r : Row, (1:ℤ) = table 0 r by decide) i
  | succ n ih =>
    rw [step,ih (by omega)]
    exact funext fun i => (advance ⟨n,by omega⟩ i).symm

lemma seed (n : ℕ) (h : n<14) :
    a n = if n=0 then 0 else table ⟨n-1,by omega⟩ 0 := by
  cases n with
  | zero => rfl
  | succ n => exact congrFun (tab n (by omega)) 0

lemma differences (n : ℕ) :
    v (n+13) = (13:ℕ) • v (n+12) - (78:ℕ) • v (n+11) + (286:ℕ) • v (n+10) - (715:ℕ) • v (n+9) + (1287:ℕ) • v (n+8) - (1716:ℕ) • v (n+7) + (1716:ℕ) • v (n+6) - (1287:ℕ) • v (n+5) + (715:ℕ) • v (n+4) - (286:ℕ) • v (n+3) + (78:ℕ) • v (n+2) - (13:ℕ) • v (n+1) + v n := by
  induction n with
  | zero =>
    simp (disch := decide) only [Nat.zero_add,tab]
    exact funext ((by decide +kernel) : ∀ i : Row, _)
  | succ n ih =>
    apply Eq.trans (step (n+13))
    conv_lhs => rw [ih]
    simp only [mulVec_add, mulVec_sub, mulVec_smul, ← step]

lemma recurrence (n : ℕ) (hn : 13 < n) :
    a n = 13*a (n-1) - 78*a (n-2) + 286*a (n-3) - 715*a (n-4) + 1287*a (n-5) - 1716*a (n-6) + 1716*a (n-7) - 1287*a (n-8) + 715*a (n-9) - 286*a (n-10) + 78*a (n-11) - 13*a (n-12) + a (n-13) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+14 := ⟨n-14,by omega⟩
  simpa [value,nsmul_eq_mul] using congrFun (differences m) 0

theorem OMA.solution : type_of% @OMA.S_oeis_a202808.main := by
  refine ⟨recurrence,?_⟩
  let S := mk a
  change _ * S = _
  have lhs : (1-X)^13 * S = S - (13:ℕ) • (S*X^1) + (78:ℕ) • (S*X^2) - (286:ℕ) • (S*X^3) + (715:ℕ) • (S*X^4) - (1287:ℕ) • (S*X^5) + (1716:ℕ) • (S*X^6) - (1716:ℕ) • (S*X^7) + (1287:ℕ) • (S*X^8) - (715:ℕ) • (S*X^9) + (286:ℕ) • (S*X^10) - (78:ℕ) • (S*X^11) + (13:ℕ) • (S*X^12) - (S*X^13) := by simp only [nsmul_eq_mul]; ring
  have rhs : (X * (1 - 3*X + 69*X^2 + 98*X^3 + 224*X^4 - 470*X^5 + 607*X^6 - 459*X^7 + 228*X^8 - 71*X^9 + 13*X^10 - X^11) : ℤ⟦X⟧) = X^1 - (3:ℕ) • X^2 + (69:ℕ) • X^3 + (98:ℕ) • X^4 + (224:ℕ) • X^5 - (470:ℕ) • X^6 + (607:ℕ) • X^7 - (459:ℕ) • X^8 + (228:ℕ) • X^9 - (71:ℕ) • X^10 + (13:ℕ) • X^11 - X^12 := by simp only [nsmul_eq_mul]; ring
  rw [lhs,rhs]
  ext n
  simp only [map_add,map_sub,map_nsmul,coeff_mul_X_pow',coeff_X_pow,S,coeff_mk]
  by_cases hn : 13 < n
  · have h := recurrence n hn
    simp (disch := omega) only [if_pos, if_neg, nsmul_eq_mul]
    omega
  · interval_cases n <;> simp (disch := decide) only [seed] <;> decide +kernel
