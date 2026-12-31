import OMAReductions.R_binary_skew_symmetric_broadcast_channel_capacity_R1
import Mathlib

-- Credit: @Qwert-ly
-- Preserves upstream credits: @SkylerIreland (statement), @MonMothma1ABY (reduction)
-- Source: https://arxiv.org/abs/0901.1492
-- Credit: @SkylerIreland
-- Credit: @MonMothma1ABY
/-
For the underlying binary-input construction see Gohari, Nair and
Anantharam, Improved cardinality bounds on the auxiliary random variables
in Marton's inner bound (ISIT 2013).
-/

noncomputable section
namespace BsscRTD

open Real Finset
open OMA.S_binary_skew_symmetric_broadcast_channel_capacity
open scoped Classical

abbrev B := Fin 2
abbrev I := Set.Icc (0 : ℝ) 1
abbrev L := Real.log 2

lemma lp : 0 < L := Real.log_pos (by norm_num)

def J (t : ℝ) := binEntropy (t / 2) - t * L
def K (t : ℝ) := J (1 - t)

lemma jc : ConcaveOn ℝ I J := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := strictConcave_binEntropy.concaveOn.2
    (show x / 2 ∈ I from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (show y / 2 ∈ I from ⟨by linarith [hy.1], by linarith [hy.2]⟩) ha hb hab
  simp only [J, smul_eq_mul] at h ⊢
  rw [show (a*x+b*y)/2 = a*(x/2)+b*(y/2) by ring]
  linarith only [h]

lemma kc : ConcaveOn ℝ I K := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := jc.2 (show 1-x ∈ I from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (show 1-y ∈ I from ⟨by linarith [hy.2], by linarith [hy.1]⟩) ha hb hab
  simp only [K, smul_eq_mul] at h ⊢
  rwa [show 1-(a*x+b*y) = a*(1-x)+b*(1-y) by linarith]

lemma jpos {x : ℝ} (hx : x ∈ I) : 0 ≤ J x := by
  have h := jc.2 (show (0 : ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ I from ⟨zero_le_one, le_rfl⟩)
    (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  have h₁ : J 1 = 0 := by simp [J, one_div, L]
  simpa [smul_eq_mul, h₁, show J 0 = 0 by simp [J]] using h

-- A finite experiment with a bias and a receiver at each value of Q.
structure Law where
  n : ℕ
  w : Fin n → ℝ
  t : Fin n → ℝ
  s : Fin n → Bool
  wn : ∀ i, 0 ≤ w i
  ws : ∑ i, w i = 1
  ok : ∀ i, t i ∈ I

def Law.avg (P : Law) (f : ℝ → Bool → ℝ) := ∑ i, P.w i * f (P.t i) (P.s i)
def Law.mean (P : Law) := P.avg fun t _ => t
def Law.gap (P : Law) (f : ℝ → ℝ) := f P.mean - P.avg fun t _ => f t
def A (t : ℝ) (s : Bool) := if s then J t else 0
def D (t : ℝ) (s : Bool) := if s then 0 else K t

lemma Law.inside (P : Law) : P.mean ∈ I := by
  unfold Law.mean Law.avg
  refine ⟨sum_nonneg fun i _ => mul_nonneg (P.wn i) (P.ok i).1, ?_⟩
  exact (sum_le_sum fun i _ => mul_le_of_le_one_right (P.wn i) (P.ok i).2).trans P.ws.le

lemma Law.jensen (P : Law) {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) : 0 ≤ P.gap f := by
  unfold Law.gap Law.mean Law.avg
  apply sub_nonneg.mpr
  simpa only [smul_eq_mul] using hf.le_map_sum (fun i _ => P.wn i) P.ws
    (fun i _ => P.ok i)

-- Compute conditional and unconditional information from the same binary table.
abbrev Table := B → B → ℝ
def box (a b c d : ℝ) : Table := fun i j =>
  if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
def col (M : Table) (j : B) := ∑ i, M i j
def cost (M : Table) := ∑ i, ((∑ j, negMulLog (M i j)) - negMulLog (∑ j, M i j))
def out (M : Table) := (∑ j, negMulLog (col M j)) - negMulLog (∑ j, col M j)
def gain (M : Table) := out M - cost M

def sel {α : Type} (i j : α) (x : ℝ) := if i = j then x else 0

lemma push_eval {α β : Type} [Fintype α] (f : α → β) (p : α → ℝ) (b : β) :
    push f p b = ∑ i, sel (f i) b (p i) := rfl

lemma split_sel {α β : Type} (a c : α) (b d : β) (x : ℝ) :
    sel (a,b) (c,d) x = sel a c (sel b d x) := by
  by_cases h : a = c <;> simp [sel, h]

lemma sum_sel {α : Type} [Fintype α] (a : α) (f : α → ℝ) :
    ∑ i, sel i a (f i) = f a := by
  rw [sum_eq_single a]
  · simp [sel]
  · intro i _ hi
    simp [sel, hi]
  · simp

lemma pull_sel {α β : Type} [Fintype α] (a b : β) (f : α → ℝ) :
    ∑ i, sel a b (f i) = sel a b (∑ i, f i) := by
  by_cases h : a = b <;> simp [sel, h]

lemma ent_nat {α : Type} [Fintype α] (p : α → ℝ) :
    ent p * L = ∑ i, negMulLog (p i) := by
  simp only [ent, sum_mul, div_mul_cancel₀ _ lp.ne']

variable {n : ℕ}
def tri (M : Fin n → Table) (z : B × B × Fin n) := M z.2.2 z.1 z.2.1
def duo (M : Fin n → Table) (z : (Fin n × B) × B) := M z.1.1 z.1.2 z.2

lemma conditional (M : Fin n → Table) :
    cmi (tri M) * L = ∑ q, gain (M q) := by
  have h₁ : push (fun z : B × B × Fin n => (z.1,z.2.2)) (tri M) =
      fun z => ∑ j, M z.2 z.1 j := by
    funext ⟨i,q⟩
    simp only [push_eval, Fintype.sum_prod_type, tri, split_sel, pull_sel, sum_sel]
  have h₂ : push (fun z : B × B × Fin n => (z.2.1,z.2.2)) (tri M) =
      fun z => col (M z.2) z.1 := by
    funext ⟨j,q⟩
    simp only [push_eval, Fintype.sum_prod_type, tri, split_sel, pull_sel, sum_sel, col]
  have h₃ : push (fun z : B × B × Fin n => z.2.2) (tri M) =
      fun q => ∑ j, col (M q) j := by
    funext q
    simp only [push_eval, Fintype.sum_prod_type, tri, sum_sel, col]
    rw [sum_comm]
  rw [cmi, h₁, h₂, h₃]
  simp only [sub_mul, add_mul, ent_nat, Fintype.sum_prod_type_right, tri,
    gain, out, cost, sum_sub_distrib]
  have e : (∑ q, ∑ j, ∑ i, negMulLog (M q i j)) =
      ∑ q, ∑ i, ∑ j, negMulLog (M q i j) := sum_congr rfl fun q _ => sum_comm
  rw [e]
  ring

lemma unconditional (M : Fin n → Table) :
    mi (duo M) * L = (∑ j, negMulLog (∑ q, col (M q) j)) - ∑ q, cost (M q) := by
  have h₁ : push Prod.fst (duo M) = fun z => ∑ j, M z.1 z.2 j := by
    funext z
    rw [push_eval, Fintype.sum_prod_type]
    simp only [pull_sel, sum_sel, duo]
  have h₂ : push Prod.snd (duo M) = fun j => ∑ q, col (M q) j := by
    funext j
    simp only [push_eval, Fintype.sum_prod_type, sum_sel, duo, col]
  rw [mi, h₁, h₂]
  simp only [sub_mul, add_mul, ent_nat, Fintype.sum_prod_type, duo, cost, sum_sub_distrib]
  ring

-- Pass from (U,Y,Q) to ((Q,U),Y) without recomputing the channel law.
lemma reorder {α : Type} [Fintype α] (p : α → ℝ) (f : α → B × B × Fin n)
    (M : Fin n → Table) (h : push f p = tri M) :
    push (fun z => (((f z).2.2, (f z).1), (f z).2.1)) p = duo M := by
  funext ⟨⟨q,i⟩,j⟩
  change _ = tri M (i,j,q)
  rw [← h, push_eval, push_eval]
  exact sum_congr rfl fun z _ => by
    change sel (((f z).2.2, (f z).1), (f z).2.1) ((q,i),j) (p z) =
      sel (f z) (i,j,q) (p z)
    generalize f z = v
    rcases v with ⟨x,y,r⟩
    by_cases h : (x,y,r) = (i,j,q)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      simp [sel]
    · have hn : ((r,x),y) ≠ ((q,i),j) := by
        simp only [ne_eq, Prod.mk.injEq] at h ⊢
        tauto
      simp only [sel, if_neg h, if_neg hn]

-- Only two input atoms have mass at each q. The channel splits each in half.
abbrev Inp := B × B × B
def atom (w t : ℝ) (s : Bool) (z : Inp) :=
  if z = (0,0,0) then w * (1-t)
  else if z = (if s then (1,0,1) else (0,1,1)) then w*t else 0

def Law.pmf (P : Law) (z : Fin P.n × Inp) := atom (P.w z.1) (P.t z.1) (P.s z.1) z.2
def Law.joint (P : Law) (z : (Fin P.n × Inp) × B × B) :=
  P.pmf z.1 * bssc z.1.2.2.2 z.2

lemma atom_sum (w t : ℝ) (s : Bool) (g : Inp → ℝ) :
    ∑ z, atom w t s z * g z =
      w*(1-t)*g (0,0,0) + w*t*g (if s then (1,0,1) else (0,1,1)) := by
  cases s <;> norm_num [atom, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma Law.mass (P : Law) : ∑ z, P.pmf z = 1 := by
  rw [Fintype.sum_prod_type, ← P.ws]
  apply sum_congr rfl
  intro q _
  simpa [Law.pmf, show P.w q * (1-P.t q) + P.w q * P.t q = P.w q by ring]
    using atom_sum (P.w q) (P.t q) (P.s q) (fun _ => 1)

def uv (w t : ℝ) (s : Bool) : Table :=
  if s then box (w*(1-t)) 0 (w*t) 0 else box (w*(1-t)) (w*t) 0 0
def tableY (w t : ℝ) (s : Bool) : Table :=
  if s then box (w*(1-t)) 0 (w*t/2) (w*t/2)
  else box (w*(1-t/2)) (w*(t/2)) 0 0
def tableZ (w t : ℝ) (s : Bool) : Table :=
  if s then box (w*((1-t)/2)) (w*(1-(1-t)/2)) 0 0
  else box (w*(1-t)/2) (w*(1-t)/2) 0 (w*t)

def Law.tab (P : Law) (m : ℝ → ℝ → Bool → Table) (q : Fin P.n) :=
  m (P.w q) (P.t q) (P.s q)

lemma uv_law (P : Law) :
    push (fun z => (z.2.1,z.2.2.1,z.1)) P.pmf = tri (P.tab uv) := by
  funext ⟨i,j,q⟩
  rw [push_eval, Fintype.sum_prod_type, sum_eq_single q]
  · simp only [Fintype.sum_prod_type, split_sel, pull_sel, sum_sel, tri, Law.pmf, Law.tab]
    cases P.s q <;> fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_two, atom, uv, box, sel]
  · intro r _ hr
    simp [sel, hr]
  · simp

def observe (r : Bool) (z : Inp) (y : B × B) : B × B :=
  if r then (z.1,y.1) else (z.2.1,y.2)

lemma channel_sum (w t : ℝ) (s : Bool) (g : Inp → B × B → ℝ) :
    (∑ z : Inp, ∑ y, atom w t s z * bssc z.2.2 y * g z y) =
      w*(1-t)*(g (0,0,0) (0,0)/2 + g (0,0,0) (0,1)/2) +
      w*t*((fun z => g z (0,1)/2 + g z (1,1)/2)
        (if s then (1,0,1) else (0,1,1))) := by
  simp only [mul_assoc, ← mul_sum]
  rw [atom_sum]
  cases s <;> norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, bssc] <;> ring

lemma read_table (w t : ℝ) (s r : Bool) (i j : B) :
    (∑ z : Inp, ∑ y, atom w t s z * bssc z.2.2 y *
      (if observe r z y = (i,j) then 1 else 0)) =
      (if r then tableY else tableZ) w t s i j := by
  rw [channel_sum]
  cases r <;> cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [observe, tableY, tableZ, box] <;> ring

def obs (r : Bool) (z : (Fin n × Inp) × B × B) :=
  ((observe r z.1.2 z.2).1, (observe r z.1.2 z.2).2, z.1.1)

lemma output_law (P : Law) (r : Bool) :
    push (obs r) P.joint = tri (P.tab (if r then tableY else tableZ)) := by
  funext ⟨i,j,q⟩
  rw [push_eval, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_eq_single q]
  · change _ = (if r then tableY else tableZ) (P.w q) (P.t q) (P.s q) i j
    rw [← read_table]
    refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
    have he : obs r ((q,z),y) = (i,j,q) ↔ observe r z y = (i,j) := by
      simp [obs, Prod.ext_iff]
    by_cases ho : observe r z y = (i,j)
    · simp only [sel, if_pos (he.mpr ho), if_pos ho, mul_one, Law.joint, Law.pmf]
    · simp only [sel, if_neg (mt he.mp ho), if_neg ho, mul_zero]
  · intro k _ hk
    simp [sel, obs, hk]
  · simp
lemma fair (x : ℝ) : negMulLog (x/2) + negMulLog (x/2) - negMulLog x = x*L := by
  rw [div_eq_mul_inv, negMulLog_mul]
  have h : negMulLog 2⁻¹ = L / 2 := by
    simp only [negMulLog_def, log_inv]
    unfold L
    ring
  rw [h]
  ring

lemma binary (w t : ℝ) :
    negMulLog (w*(1-t)) + negMulLog (w*t) - negMulLog w = w * binEntropy t := by
  rw [negMulLog_mul, negMulLog_mul, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

lemma uv_zero (w t : ℝ) (s : Bool) : gain (uv w t s) = 0 := by
  cases s <;> norm_num [gain, uv, out, col, cost, Fin.sum_univ_two, box] <;> ring

lemma first_cols (w t : ℝ) (s : Bool) :
    col (tableY w t s) 0 = w*(1-t/2) ∧ col (tableY w t s) 1 = w*(t/2) := by
  cases s <;> constructor <;> norm_num [col, tableY, box, Fin.sum_univ_two] <;> ring

lemma second_cols (w t : ℝ) (s : Bool) :
    col (tableZ w t s) 0 = w*((1-t)/2) ∧ col (tableZ w t s) 1 = w*(1-(1-t)/2) := by
  cases s <;> constructor <;> norm_num [col, tableZ, box, Fin.sum_univ_two] <;> ring

lemma first_cost (w t : ℝ) (s : Bool) :
    cost (tableY w t s) = w * binEntropy (t/2) - w * A t s := by
  cases s
  · norm_num [cost, tableY, Fin.sum_univ_two, box, A,
      show w*(1-t/2)+w*(t/2) = w by ring, binary]
  · norm_num [cost, tableY, Fin.sum_univ_two, box, A, J,
      show w*t/2+w*t/2 = w*t by ring]
    rw [show 2 * (w * t / 2) = w * t by ring]
    linarith only [fair (w*t)]

lemma second_cost (w t : ℝ) (s : Bool) :
    cost (tableZ w t s) = w * binEntropy ((1-t)/2) - w * D t s := by
  cases s
  · norm_num [cost, tableZ, Fin.sum_univ_two, box, D, K, J,
      show w*(1-t)/2+w*(1-t)/2 = w*(1-t) by ring]
    rw [show 2 * (w * (1 - t) / 2) = w * (1 - t) by ring]
    linarith only [fair (w*(1-t))]
  · norm_num [cost, tableZ, Fin.sum_univ_two, box, D,
      show w*((1-t)/2)+w*(1-(1-t)/2) = w by ring]
    <;> linarith only [binary w ((1-t)/2)]

lemma first_gain (w t : ℝ) (s : Bool) : gain (tableY w t s) = w * A t s := by
  rw [gain, first_cost, out, Fin.sum_univ_two, Fin.sum_univ_two,
    (first_cols w t s).1, (first_cols w t s).2, show w*(1-t/2)+w*(t/2) = w by ring, binary]
  ring

lemma second_gain (w t : ℝ) (s : Bool) : gain (tableZ w t s) = w * D t s := by
  rw [gain, second_cost, out, Fin.sum_univ_two, Fin.sum_univ_two,
    (second_cols w t s).1, (second_cols w t s).2,
    show w*((1-t)/2)+w*(1-(1-t)/2) = w by ring]
  linarith only [binary w ((1-t)/2)]

lemma mi_first (P : Law) :
    mi (duo (P.tab tableY)) * L = P.gap J + P.avg A := by
  rw [unconditional, Fin.sum_univ_two]
  simp only [Law.tab, (first_cols _ _ _).1, (first_cols _ _ _).2, first_cost,
    Law.gap, Law.mean, Law.avg, J, mul_sub, mul_one, ← mul_assoc, ← mul_div_assoc,
    sum_sub_distrib, ← sum_mul, ← Finset.sum_div, P.ws]
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

lemma mi_second (P : Law) :
    mi (duo (P.tab tableZ)) * L = P.gap K + P.avg D := by
  rw [unconditional, Fin.sum_univ_two]
  simp only [Law.tab, (second_cols _ _ _).1, (second_cols _ _ _).2, second_cost,
    Law.gap, Law.mean, Law.avg, K, J, mul_sub, mul_one, ← mul_assoc, ← mul_div_assoc,
    sum_sub_distrib, ← sum_mul, ← Finset.sum_div, P.ws]
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

abbrev Four := ℝ × ℝ × ℝ × ℝ
def bounds (P : Law) : Four :=
  (P.gap J + P.avg A, P.gap K + P.avg D,
    P.gap J + P.avg A + P.avg D, P.gap K + P.avg A + P.avg D)
def rates (p : ℝ × ℝ) : Four :=
  (p.1*L,p.2*L,(p.1+p.2)*L,(p.1+p.2)*L)

lemma marton (P : Law) (p : ℝ × ℝ) (hx : 0 ≤ p.1) (hy : 0 ≤ p.2)
    (h : rates p ≤ bounds P) : p ∈ martonInnerBound bssc := by
  have h₁ := reorder P.joint _ _ (output_law P true)
  have h₂ := reorder P.joint _ _ (output_law P false)
  have hc : cmi (tri (P.tab uv)) * L = 0 := by
    simp [conditional, Law.tab, uv_zero]
  have ha : cmi (tri (P.tab tableY)) * L = P.avg A := by
    simp only [conditional, Law.tab, first_gain, Law.avg]
  have hd : cmi (tri (P.tab tableZ)) * L = P.avg D := by
    simp only [conditional, Law.tab, second_gain, Law.avg]
  unfold martonInnerBound
  apply subset_closure
  refine ⟨hx,hy,P.n,2,2,P.pmf,?_,P.mass,?_⟩
  · rintro ⟨q,z⟩
    change 0 ≤ atom (P.w q) (P.t q) (P.s q) z
    unfold atom
    split
    · exact mul_nonneg (P.wn q) (sub_nonneg.mpr (P.ok q).2)
    · split_ifs <;> first | exact mul_nonneg (P.wn q) (P.ok q).1 | exact le_rfl
  · let m := fun r : Bool => mi (push (fun z =>
      (((obs r z).2.2, (obs r z).1), (obs r z).2.1)) P.joint)
    let k := fun r : Bool => cmi (push (obs r) P.joint)
    let e := cmi (push (fun z => (z.2.1,z.2.2.1,z.1)) P.pmf)
    change p.1 ≤ m true ∧ p.2 ≤ m false ∧ p.1+p.2 ≤ m true + k false - e ∧
      p.1+p.2 ≤ k true + m false - e
    dsimp only [m, k, e]
    rw [h₁, h₂, output_law, output_law, uv_law]
    change p.1 ≤ mi (duo (P.tab tableY)) ∧ p.2 ≤ mi (duo (P.tab tableZ)) ∧
      p.1+p.2 ≤ mi (duo (P.tab tableY)) + cmi (tri (P.tab tableZ)) - cmi (tri (P.tab uv)) ∧
      p.1+p.2 ≤ cmi (tri (P.tab tableY)) + mi (duo (P.tab tableZ)) - cmi (tri (P.tab uv))
    simp only [Prod.le_def, rates, bounds] at h
    refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_mul_le_mul_right _ lp <;>
      simp only [sub_mul, add_mul, mi_first, mi_second, ha, hd, hc] <;>
      linarith only [h.1, h.2.1, h.2.2.1, h.2.2.2]

-- Mixing experiments preserves averages and increases both Jensen gaps.
def mix (P Q : Law) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) : Law where
  n := P.n + Q.n
  w := Fin.append (fun i => a*P.w i) (fun i => b*Q.w i)
  t := Fin.append P.t Q.t
  s := Fin.append P.s Q.s
  wn := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using mul_nonneg ha (P.wn i)
    | right i => simpa only [Fin.append_right] using mul_nonneg hb (Q.wn i)
  ws := by simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right,
                       ← mul_sum, P.ws, Q.ws, mul_one, h]
  ok := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using P.ok i
    | right i => simpa only [Fin.append_right] using Q.ok i

lemma avg_mix (P Q : Law) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1)
    (f : ℝ → Bool → ℝ) :
    (mix P Q a b ha hb h).avg f = a * P.avg f + b * Q.avg f := by
  unfold Law.avg mix
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, mul_assoc, ← mul_sum]

lemma gap_mix (P Q : Law) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1)
    {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) :
    a * P.gap f + b * Q.gap f ≤ (mix P Q a b ha hb h).gap f := by
  have e := hf.2 P.inside Q.inside ha hb h
  simp only [Law.gap, Law.mean, avg_mix, smul_eq_mul] at e ⊢
  linarith only [e]

def region : Set Four := {z | ∃ P : Law, z ≤ bounds P}

lemma convex_region : Convex ℝ region := by
  rintro x ⟨P,hx⟩ y ⟨Q,hy⟩ a b ha hb h
  refine ⟨mix P Q a b ha hb h, ?_⟩
  have j := gap_mix P Q ha hb h jc
  have k := gap_mix P Q ha hb h kc
  simp only [bounds, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, avg_mix] at hx hy ⊢
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hx.1 ha,
                           mul_le_mul_of_nonneg_left hy.1 hb, j],
    by linarith only [mul_le_mul_of_nonneg_left hx.2.1 ha,
                      mul_le_mul_of_nonneg_left hy.2.1 hb, k],
    by linarith only [mul_le_mul_of_nonneg_left hx.2.2.1 ha,
                      mul_le_mul_of_nonneg_left hy.2.2.1 hb, j],
    by linarith only [mul_le_mul_of_nonneg_left hx.2.2.2 ha,
                      mul_le_mul_of_nonneg_left hy.2.2.2 hb, k]⟩

lemma bounds_pos (P : Law) : 0 ≤ bounds P := by
  have a : 0 ≤ P.avg A := by
    unfold Law.avg
    refine sum_nonneg fun i _ => mul_nonneg (P.wn i) ?_
    unfold A
    split
    · exact jpos (P.ok i)
    · exact le_rfl
  have d : 0 ≤ P.avg D := by
    unfold Law.avg
    refine sum_nonneg fun i _ => mul_nonneg (P.wn i) ?_
    have ht := P.ok i
    simp only [D, K]
    split
    · exact le_rfl
    · exact jpos ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have j := P.jensen jc
  have k := P.jensen kc
  exact ⟨add_nonneg j a, add_nonneg k d, add_nonneg (add_nonneg j a) d,
    add_nonneg (add_nonneg k a) d⟩

def single (t : ℝ) (s : Bool) (ht : t ∈ I) : Law :=
  ⟨1, fun _ => 1, fun _ => t, fun _ => s, fun _ => zero_le_one, by simp, fun _ => ht⟩

-- Clip the first rate to the sum budget, then allocate the remainder.
def recover (z : Four) : ℝ × ℝ :=
  let S := min z.2.2.1 z.2.2.2
  let x := max 0 (min z.1 S)
  (x/L, max 0 (min z.2.1 (S-x))/L)

lemma recover_mem : Set.MapsTo recover region (martonInnerBound bssc) := by
  rintro z ⟨P,hz⟩
  simp only [Prod.le_def] at hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hz
  have hp := bounds_pos P
  let S := min z.2.2.1 z.2.2.2
  let x := max 0 (min z.1 S)
  have sx : S ≤ (bounds P).2.2.1 := (min_le_left _ _).trans h₃
  have sy : S ≤ (bounds P).2.2.2 := (min_le_right _ _).trans h₄
  have xs : x ≤ (bounds P).2.2.1 := max_le hp.2.2.1 ((min_le_right _ _).trans sx)
  have xt : x ≤ (bounds P).2.2.2 := max_le hp.2.2.2 ((min_le_right _ _).trans sy)
  refine marton P (recover z) ?_ ?_ ?_
  · exact div_nonneg (le_max_left _ _) lp.le
  · exact div_nonneg (le_max_left _ _) lp.le
  change rates (x/L, max 0 (min z.2.1 (S-x))/L) ≤ bounds P
  simp only [rates, Prod.le_def, add_mul, div_mul_cancel₀ _ lp.ne']
  refine ⟨max_le hp.1 ((min_le_left _ _).trans h₁),
    max_le hp.2.1 ((min_le_left _ _).trans h₂), ?_, ?_⟩
  · rw [add_comm, ← le_sub_iff_add_le]
    exact max_le (sub_nonneg.mpr xs) ((min_le_right _ _).trans (by linarith only [sx]))
  · rw [add_comm, ← le_sub_iff_add_le]
    exact max_le (sub_nonneg.mpr xt) ((min_le_right _ _).trans (by linarith only [sy]))

lemma outside (p : ℝ × ℝ) (hx : 0 ≤ p.1) (hy : 0 ≤ p.2)
    (hp : p ∉ martonInnerBound bssc) : rates p ∉ closure region := by
  intro h
  have hc : Continuous recover := by unfold recover; fun_prop
  have hm := recover_mem.closure_left hc (by unfold martonInnerBound; exact isClosed_closure) h
  have x := mul_nonneg hx lp.le
  have y := mul_nonneg hy lp.le
  have hr : recover (rates p) = p := by
    simp only [recover, rates, min_self, add_mul, min_eq_left (le_add_of_nonneg_right y),
      max_eq_right x, add_sub_cancel_left, max_eq_right y, mul_div_cancel_right₀ _ lp.ne']
  rw [hr] at hm
  exact hp hm

-- The four coordinates dualize the two individual and two sum constraints.
lemma separate (p : ℝ × ℝ) (hp : rates p ∉ closure region) :
    ∃ x y z w H : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w ∧ 0 < H ∧
      H < ((x+z+w)*p.1 + (y+z+w)*p.2)*L ∧
      ∀ P : Law, (x+z)*P.gap J + (y+w)*P.gap K +
        (x+z+w)*P.avg A + (y+z+w)*P.avg D ≤ H := by
  obtain ⟨f,H,hs,ht⟩ := geometric_hahn_banach_closed_point
    convex_region.closure isClosed_closure hp
  have low (r : Four) (hr : r ≤ 0) : f r < H :=
    hs r (subset_closure ⟨single 0 true ⟨le_rfl,zero_le_one⟩, hr.trans (bounds_pos _)⟩)
  have hH : 0 < H := by simpa using low 0 le_rfl
  have pos (e : Four) (he : 0 ≤ e) : 0 ≤ f e := by
    by_contra! hn
    have h := low ((H / f e) • e)
      (smul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hH.le hn.le) he)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn.ne] at h
    exact lt_irrefl _ h
  let X : Four := (1,0,0,0)
  let Y : Four := (0,1,0,0)
  let Z : Four := (0,0,1,0)
  let W : Four := (0,0,0,1)
  have coord (r : Four) :
      f r = r.1*f X + r.2.1*f Y + r.2.2.1*f Z + r.2.2.2*f W := by
    have e : r.1 • X + r.2.1 • Y + r.2.2.1 • Z + r.2.2.2 • W = r := by
      ext <;> simp [X,Y,Z,W,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    calc
      f r = f (r.1 • X + r.2.1 • Y + r.2.2.1 • Z + r.2.2.2 • W) := congrArg f e.symm
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  refine ⟨f X,f Y,f Z,f W,H,pos X ?_,pos Y ?_,pos Z ?_,pos W ?_,hH,?_,?_⟩
  · simp [X,Prod.le_def]
  · simp [Y,Prod.le_def]
  · simp [Z,Prod.le_def]
  · simp [W,Prod.le_def]
  · rw [coord] at ht
    simp only [rates] at ht
    linarith only [ht]
  · intro P
    have h := hs (bounds P) (subset_closure ⟨P,le_rfl⟩)
    rw [coord] at h
    simp only [bounds] at h
    linarith only [h]

def Test (u v a b H : ℝ) : Prop :=
  ∀ P : Law, a*P.gap J + b*P.gap K + u*P.avg A + v*P.avg D ≤ H

lemma dual (p : ℝ × ℝ) (hp : rates p ∉ closure region) :
    ∃ u v a b H : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = 1 ∧ 0 ≤ a ∧ a ≤ u ∧ 0 ≤ b ∧ b ≤ v ∧
      a+b = max u v ∧ H < (u*p.1+v*p.2)*L ∧ Test u v a b H := by
  obtain ⟨x,y,z,w,H,hx,hy,hz,hw,hH,ht,h⟩ := separate p hp
  let u := x+z+w
  let v := y+z+w
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  change H < (u*p.1+v*p.2)*L at ht
  have hn : 0 < u+v := by
    by_contra! hle
    rw [show u = 0 by linarith, show v = 0 by linarith] at ht
    linarith only [ht,hH]
  obtain ⟨a,b,ha,hau,hb,hbv,hab,haj,hbk⟩ :
      ∃ a b : ℝ, 0 ≤ a ∧ a ≤ u ∧ 0 ≤ b ∧ b ≤ v ∧ a+b = max u v ∧
        a ≤ x+z ∧ b ≤ y+w := by
    unfold u v
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right (by linarith : x+z+w ≤ y+z+w)]
      exact ⟨z,y+w,by linarith,by linarith,by linarith,by linarith,by ring,by linarith,le_rfl⟩
    · rw [max_eq_left (by linarith : y+z+w ≤ x+z+w)]
      exact ⟨x+z,w,by linarith,by linarith,hw,by linarith,rfl,le_rfl,by linarith⟩
  refine ⟨u/(u+v),v/(u+v),a/(u+v),b/(u+v),H/(u+v),div_nonneg hu hn.le,
    div_nonneg hv hn.le,by rw [← add_div, div_self hn.ne'],div_nonneg ha hn.le,
    div_le_div_of_nonneg_right hau hn.le,div_nonneg hb hn.le,
    div_le_div_of_nonneg_right hbv hn.le,?_,?_,?_⟩
  · rw [← add_div, hab]
    rcases le_total u v with e | e
    · rw [max_eq_right e, max_eq_right (div_le_div_of_nonneg_right e hn.le)]
    · rw [max_eq_left e, max_eq_left (div_le_div_of_nonneg_right e hn.le)]
  · simp only [div_mul_eq_mul_div, ← add_div]
    exact (div_lt_div_iff_of_pos_right hn).mpr ht
  · intro P
    simp only [div_mul_eq_mul_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hn.le
    unfold u v
    linarith only [h P, mul_le_mul_of_nonneg_right haj (P.jensen jc),
      mul_le_mul_of_nonneg_right hbk (P.jensen kc)]

-- The two moments are the mean bias and the mean residual private reward.
def moments (F : ℝ → Bool → ℝ) : Set (ℝ × ℝ) :=
  Set.range fun P : Law => (P.mean, P.avg F)

lemma moments_convex (F : ℝ → Bool → ℝ) : Convex ℝ (moments F) := by
  rintro _ ⟨P,rfl⟩ _ ⟨Q,rfl⟩ a b ha hb h
  refine ⟨mix P Q a b ha hb h, ?_⟩
  ext <;> simp only [Law.mean, avg_mix, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]

lemma point_mem (F : ℝ → Bool → ℝ) {t : ℝ} (ht : t ∈ I) (s : Bool) :
    (t, F t s) ∈ closure (moments F) := by
  apply subset_closure
  exact ⟨single t s ht, by unfold Law.mean Law.avg single; simp [Fin.sum_univ_one]⟩

def capSet (g : ℝ → ℝ) (U : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ I ∧ g z.1 ≤ z.2 ∧ z.2 ≤ U}

lemma cap_convex {g : ℝ → ℝ} (hg : ConvexOn ℝ I g) (U : ℝ) :
    Convex ℝ (capSet g U) := by
  rintro x ⟨hx,h₁,h₂⟩ y ⟨hy,h₃,h₄⟩ a b ha hb h
  refine ⟨hg.1 hx hy ha hb h, (hg.2 hx hy ha hb h).trans ?_, ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₃ hb)
  · change a*x.2+b*y.2 ≤ U
    linarith only [mul_le_mul_of_nonneg_left h₂ ha, mul_le_mul_of_nonneg_left h₄ hb,
      congrArg (fun t => t*U) h]

lemma cap_compact {g : ℝ → ℝ} (hg : Continuous g) (U : ℝ) :
    IsCompact (capSet g U) := by
  obtain ⟨l,hl⟩ := (isCompact_Icc : IsCompact I).bddBelow_image hg.continuousOn
  have h : IsClosed (capSet g U) :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hg.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  refine ((isCompact_Icc : IsCompact I).prod (isCompact_Icc (a := l) (b := U))).of_isClosed_subset h ?_
  rintro z ⟨hz,h₁,h₂⟩
  exact ⟨hz, (hl (Set.mem_image_of_mem g hz)).trans h₁, h₂⟩

lemma affine_bound (F : ℝ → Bool → ℝ) (g : ℝ → ℝ) (hg : Continuous g)
    (hc : ConvexOn ℝ I g) {ε : ℝ} (he : 0 < ε)
    (h : ∀ P : Law, P.avg F + ε ≤ g P.mean) :
    ∃ c d : ℝ, ∀ t ∈ I, (∀ s, F t s ≤ c+d*t) ∧ c+d*t ≤ g t := by
  obtain ⟨U,hU⟩ := (isCompact_Icc : IsCompact I).bddAbove_image hg.continuousOn
  have topmem (t : ℝ) (ht : t ∈ I) : (t,g t) ∈ capSet g U :=
    ⟨ht,le_rfl,hU (Set.mem_image_of_mem g ht)⟩
  have sub : closure (moments F) ⊆ {z : ℝ × ℝ | z.2+ε ≤ g z.1} := by
    refine closure_minimal ?_ (isClosed_le (continuous_snd.add continuous_const)
      (hg.comp continuous_fst))
    rintro _ ⟨P,rfl⟩
    exact h P
  have hd : Disjoint (closure (moments F)) (capSet g U) := by
    refine Set.disjoint_left.mpr fun z hz ht => ?_
    have hz' : z.2+ε ≤ g z.1 := sub hz
    exact (not_lt_of_ge (hz'.trans ht.2.1)) (lt_add_of_pos_right _ he)
  obtain ⟨f,r,R,h₁,hr,h₂⟩ := geometric_hahn_banach_closed_compact
    (moments_convex F).closure isClosed_closure (cap_convex hc U) (cap_compact hg U) hd
  let x := f (1,0)
  let y := f (0,1)
  have coord (t v : ℝ) : f (t,v) = t*x+v*y := by
    calc
      _ = f (t • ((1,0) : ℝ × ℝ) + v • ((0,1) : ℝ × ℝ)) := by
        simp [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul, x, y]
  have bot (t : ℝ) (ht : t ∈ I) (s : Bool) : t*x+F t s*y < r :=
    (coord t _).symm.trans_lt (h₁ _ (point_mem F ht s))
  have top (t : ℝ) (ht : t ∈ I) : r < t*x+g t*y :=
    hr.trans ((h₂ _ (topmem t ht)).trans_eq (coord t _))
  have h₀ : (0 : ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have hy : 0 < y := by
    have e : F 0 true + ε ≤ g 0 := sub (point_mem F h₀ true)
    by_contra! hy
    linarith only [bot 0 h₀ true, top 0 h₀,
      mul_le_mul_of_nonpos_right (show F 0 true ≤ g 0 by linarith only [e,he]) hy]
  refine ⟨r/y,-x/y,fun t ht => ?_⟩
  rw [div_mul_eq_mul_div, ← add_div]
  constructor
  · intro s
    rw [le_div_iff₀ hy]
    linarith only [bot t ht s]
  · rw [div_le_iff₀ hy]
    linarith only [top t ht]

lemma sandwich {u v a b H C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (test : Test u v a b H) (hC : H < C) :
    ∃ c d : ℝ, ∀ t ∈ I, max (u*J t) (v*K t) ≤ a*J t+b*K t+c+d*t ∧
      a*J t+b*K t+c+d*t ≤ C := by
  let F := fun t s => u*A t s + v*D t s - a*J t - b*K t
  let g := fun t => C - a*J t - b*K t
  have hg : Continuous g := by unfold g K J; fun_prop
  have hc : ConvexOn ℝ I g := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy k l hk hl h
    have h₁ := mul_le_mul_of_nonneg_left (jc.2 hx hy hk hl h) ha
    have h₂ := mul_le_mul_of_nonneg_left (kc.2 hx hy hk hl h) hb
    simp only [g, smul_eq_mul] at h₁ h₂ ⊢
    linarith only [h₁,h₂,congrArg (fun t => t*C) h]
  have bound (P : Law) : P.avg F + (C-H) ≤ g P.mean := by
    have idF : P.avg F = u*P.avg A + v*P.avg D -
        a*P.avg (fun t _ => J t) - b*P.avg (fun t _ => K t) := by
      simp only [Law.avg, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      unfold F
      ring
    rw [idF]
    have e := test P
    simp only [Law.gap, g] at e ⊢
    linarith only [e]
  obtain ⟨c,d,h⟩ := affine_bound F g hg hc (sub_pos.mpr hC) bound
  refine ⟨c,d,fun t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := h t ht
  have e := h₁ true
  have f := h₁ false
  simp [F,A,D,g] at e f h₂
  exact ⟨max_le (by linarith only [e]) (by linarith only [f]), by linarith only [h₂]⟩

end BsscRTD
end

open BsscRTD in
theorem OMA.solution : OMA.R_binary_skew_symmetric_broadcast_channel_capacity_R1.H2 := by
  intro p hx hy hp
  obtain ⟨u,v,a,b,H,hu,hv,hs,ha,hau,hb,hbv,hab,hH,test⟩ := dual p (outside p hx hy hp)
  obtain ⟨C,h₁,h₂⟩ := exists_between hH
  obtain ⟨c,d,h⟩ := sandwich ha hb test h₁
  exact ⟨u,v,a,b,c,d,C,hu,hv,hs,ha,hau,hb,hbv,hab,h₂,h⟩
