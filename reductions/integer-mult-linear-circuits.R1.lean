import OMAStatements.S_integer_mult_linear_circuits
import Mathlib

/-!
# Odd squaring with alternate low outputs

Source: https://lefttosolve.com/cs/p/integer-mult-linear-circuits
Credit: @kumagi

The circuit model is precisely the list of De Morgan gates in the statement.
The only open step is H2. Both directions below are gate-level reductions.
-/

namespace OMA.R_integer_mult_linear_circuits_R1
open OMA.S_integer_mult_linear_circuits

private def good (m : ℕ) (G : List Gate) : Prop :=
  ∀ k : Fin G.length, ∀ w ∈ G[k].wires, w < m + k.val

private def run (G : List Gate) (v : List Bool) :=
  G.foldl (fun a g => a ++ [g.eval a]) v

private def route (m n d : ℕ) (ρ : ℕ → ℕ) (i : ℕ) :=
  if i < m then ρ i else if i < m+2 then n + (i-m) else n+2+d+(i-(m+2))

private def rewire (r : ℕ → ℕ) : Gate → Gate
  | .and i j => .and (r i) (r j)
  | .or i j => .or (r i) (r j)
  | .not i => .not (r i)

/-- Splice a projected circuit after any valid prefix, preserving both
output lists and charging exactly the sum of the two gate counts. -/
def H1 : Prop := ∀ (m n : ℕ) (D K : Circuit) (ρ : ℕ → ℕ),
    D.Valid n → K.Valid m → (∀ i < m, ρ i < n+2) →
    ∃ B : Circuit, B.Valid n ∧ B.gates.length = D.gates.length + K.gates.length ∧
      ∀ x y : List Bool, x.length = n → y.length = m →
        (∀ i < m, (x ++ [false,true]).getD (ρ i) false = y.getD i false) →
        B.eval x = D.eval x ++ K.eval y

/-- Only odd inputs. For a 2t-bit input with t a power of two, return
the t even-indexed bits strictly below position 2t in its square. -/
def H2 : Prop := ∃ C T : ℕ, ∀ t ≥ T, (∃ j : ℕ, t = 2^j) →
    ∃ K : Circuit, K.Valid (2*t) ∧ K.gates.length ≤ C*t ∧
      ∀ x : ℕ, x < 2^(2*t) → x % 2 = 1 →
        K.eval (bitsOf (2*t) x) =
          List.ofFn (fun i : Fin t => (x*x).testBit (2*i.val))

section Compiler

private lemma rightD {α : Type} (x y : List α) (a : α) {i : ℕ} (h : x.length ≤ i) :
    (x ++ y).getD i a = y.getD (i-x.length) a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private lemma run_length (G : List Gate) (v : List Bool) :
    (run G v).length = v.length + G.length := by
  induction G generalizing v with
  | nil => simp [run]
  | cons g G ih =>
    change (run G (v ++ [g.eval v])).length = _
    rw [ih]; simp; omega

private lemma unchanged (G : List Gate) (v : List Bool) {i : ℕ} (hi : i < v.length) :
    (run G v).getD i false = v.getD i false := by
  induction G generalizing v with
  | nil => rfl
  | cons g G ih =>
    change (run G (v ++ [g.eval v])).getD i false = _
    rw [ih _ (by simp; omega), List.getD_append _ _ _ _ hi]

private lemma good_cons {g : Gate} {G : List Gate} {m : ℕ} :
    good m (g::G) ↔ (∀ w ∈ g.wires, w < m) ∧ good (m+1) G := by
  constructor
  · intro h
    refine ⟨fun w hw => h ⟨0,by simp⟩ w hw, ?_⟩
    intro k w hw
    have t := h ⟨k.val+1,by simp⟩ w (by simpa using hw)
    simp only at t
    omega
  · rintro ⟨a,b⟩ ⟨i,hi⟩ w hw
    cases i with
    | zero => exact a _ hw
    | succ i =>
      have h := b ⟨i,by simpa using hi⟩ w (by simpa using hw)
      simp only at h ⊢
      omega

private lemma good_append {G H : List Gate} {m : ℕ} (a : good m G)
    (b : good (m + G.length) H) : good m (G ++ H) := by
  induction G generalizing m with
  | nil => simpa using b
  | cons g G ih =>
    rw [List.cons_append, good_cons]
    obtain ⟨h,t⟩ := good_cons.mp a
    refine ⟨h, ih t ?_⟩
    rwa [show m + 1 + G.length = m + (g::G).length by simp;omega]

private lemma ren_eval (g : Gate) (r : ℕ → ℕ) (v w : List Bool)
    (h : ∀ i ∈ g.wires, w.getD (r i) false = v.getD i false) :
    (rewire r g).eval w = g.eval v := by
  cases g <;> simp [Gate.wires] at h <;> simp [rewire, Gate.eval, h]

private lemma wires_map (g : Gate) (r : ℕ → ℕ) :
    (rewire r g).wires = g.wires.map r := by cases g <;> rfl

private lemma simulate {G : List Gate} {v w : List Bool} {r : ℕ → ℕ}
    (hg : good v.length G)
    (h : ∀ i < v.length, r i < w.length ∧ w.getD (r i) false = v.getD i false)
    (new : ∀ j, r (v.length+j) = w.length+j) :
    good w.length (G.map (rewire r)) ∧
      ∀ i < v.length + G.length, r i < w.length + G.length ∧
        (run (G.map (rewire r)) w).getD (r i) false = (run G v).getD i false := by
  induction G generalizing v w with
  | nil => exact ⟨by intro k; exact Fin.elim0 k, h⟩
  | cons g G ih =>
    obtain ⟨a,b⟩ := good_cons.mp hg
    have eval := ren_eval g r v w (fun i hi => (h i (a i hi)).2)
    let v' := v ++ [g.eval v]
    let w' := w ++ [(rewire r g).eval w]
    have lv : v'.length = v.length + 1 := by simp [v']
    have lw : w'.length = w.length + 1 := by simp [w']
    have t : ∀ i < v'.length, r i < w'.length ∧ w'.getD (r i) false = v'.getD i false := by
      intro i hi
      rw [lw]
      by_cases e : i < v.length
      · obtain ⟨u,q⟩ := h i e
        exact ⟨by omega, by unfold w' v'; rw [List.getD_append _ _ _ _ u,
          List.getD_append _ _ _ _ e, q]⟩
      have s : i = v.length := by omega
      subst i
      have m : r v.length = w.length := new 0
      rw [m]
      exact ⟨by omega, by unfold w' v'; rw [rightD _ _ _ le_rfl, rightD _ _ _ le_rfl,
        Nat.sub_self, Nat.sub_self, eval]⟩
    have u : ∀ j, r (v'.length+j) = w'.length+j := by
      intro j
      rw [lv,lw,add_assoc,add_assoc,new]
    obtain ⟨ok,eq⟩ := ih (v := v') (by rwa [lv]) t u
    rw [List.map_cons,good_cons]
    refine ⟨⟨?_,by rwa [lw] at ok⟩,?_⟩
    · intro i hi
      rw [wires_map] at hi
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
      exact (h _ (a _ hk)).1
    · intro i hi
      simp only [List.length_cons] at hi ⊢
      obtain ⟨x,y⟩ := eq i (by omega)
      exact ⟨by omega,y⟩

theorem H1_holds : H1 := by
  intro m n D K ρ hd hk hr
  let r := route m n D.gates.length ρ
  have bound (i j : ℕ) (hi : i < m+2+j) : r i < n+2+D.gates.length+j := by
    unfold r route
    split
    · have := hr i (by assumption)
      omega
    split <;> omega
  let B : Circuit := ⟨D.gates ++ K.gates.map (rewire r), D.outs ++ K.outs.map r⟩
  refine ⟨B,⟨?_,?_⟩,by simp [B],?_⟩
  · apply good_append (G := D.gates) (m := n+2) hd.1
    intro k i hi
    have h : k.val < K.gates.length := by simpa using k.isLt
    change i ∈ ((K.gates.map (rewire r))[k.val]).wires at hi
    rw [List.getElem_map, wires_map] at hi
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi
    exact bound w k.val (hk.1 ⟨k.val,h⟩ w hw)
  · intro i hi
    simp only [B,List.length_append,List.length_map]
    rcases List.mem_append.mp hi with h|h
    · have := hd.2 i h
      omega
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      have := bound j _ (hk.2 j hj)
      omega
  intro x y lx ly h
  let v := y ++ [false,true]
  let w := D.wireValues x
  have lv : v.length = m+2 := by simp [v,ly]
  have lw : w.length = n+2+D.gates.length := by
    change (run D.gates (x ++ _)).length = _
    rw [run_length];simp [lx]
  have old (i : ℕ) (hi : i < v.length) :
      r i < w.length ∧ w.getD (r i) false = v.getD i false := by
    have hri : r i < n+2 := by
      unfold r route
      split
      · exact hr _ (by assumption)
      split <;> omega
    refine ⟨by omega, ?_⟩
    change (run D.gates (x ++ [false,true])).getD (r i) false = _
    rw [unchanged _ _ (by simp [lx]; omega)]
    unfold r route v
    by_cases e : i < m
    · rw [if_pos e, List.getD_append y _ _ i (by omega), h i e]
    rw [if_neg e,if_pos (by omega), rightD x _ _ (by omega),rightD y _ _ (by omega),
      lx,ly,Nat.add_sub_cancel_left]
  have fut : ∀ j, r (v.length+j) = w.length+j := by
    intro j
    rw [lw,lv]
    unfold r route
    split_ifs <;> omega
  have e := (simulate (G := K.gates) (by rw [lv]; exact hk.1) old fut).2
  unfold Circuit.eval
  rw [show B.outs = D.outs ++ K.outs.map r from rfl,List.map_append,List.map_map]
  have wb : B.wireValues x = run (K.gates.map (rewire r)) w := by
    simp [B,w,Circuit.wireValues,run,List.foldl_append]
  rw [wb]
  congr 1
  · exact List.map_eq_map_iff.mpr fun i hi => unchanged _ w (by rw [lw]; exact hd.2 i hi)
  · exact List.map_eq_map_iff.mpr fun i hi => (e i (by rw [lv]; exact hk.2 i hi)).2

end Compiler

private lemma eval_length (K : Circuit) (x : List Bool) :
    (K.eval x).length = K.outs.length := List.length_map _

private lemma readFn {n : ℕ} {f : Fin n → Bool} {i : ℕ} (h : i < n) :
    (List.ofFn f).getD i false = f ⟨i,h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa),List.getElem_ofFn]

private lemma select {K : Circuit} {m n : ℕ} (hv : K.Valid m)
    (f : Fin n → ℕ) (h : ∀ i, f i < K.outs.length) :
    ∃ D : Circuit, D.Valid m ∧ D.gates.length = K.gates.length ∧ ∀ x : List Bool,
      D.eval x = List.ofFn (fun i : Fin n => (K.eval x).getD (f i) false) := by
  let D : Circuit := ⟨K.gates,List.ofFn (fun i : Fin n => K.outs[f i]'(h i))⟩
  refine ⟨D,⟨hv.1,?_⟩,rfl,?_⟩
  · intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact hv.2 _ (List.getElem_mem _)
  · intro x
    simp only [Circuit.eval,D,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h i),List.getElem_map]
    rfl

private lemma low {a b i l : ℕ} (hi : i < l) :
    (a + 2^l * b).testBit i = a.testBit i := by
  have t := Nat.testBit_mod_two_pow (a + 2^l * b) l i
  rw [Nat.add_mul_mod_self_left,Nat.testBit_mod_two_pow] at t
  simpa [hi] using t.symm

private lemma high {a b i l : ℕ} (ha : a < 2^l) (hi : l ≤ i) :
    (a + 2^l * b).testBit i = b.testBit (i-l) := by
  have t := Nat.testBit_div_two_pow (n := l) (a + 2^l*b) (i-l)
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ha,
    zero_add,Nat.sub_add_cancel hi] at t
  exact t.symm

private lemma pack_lt {a b l h : ℕ} (ha : a < 2^l) (hb : b < 2^h) :
    a + 2^l * b < 2^(l+h) := by
  rw [pow_add]
  have v := Nat.mul_le_mul_left (2^l) hb
  rw [Nat.mul_succ] at v
  omega

private def input (n r a b : ℕ) := 1 + 2^(n+1) * (a + 2^(2*n+1+r)*b)

private lemma input_odd (n r a b : ℕ) : input n r a b % 2 = 1 := by
  unfold input
  rw [pow_succ',mul_assoc,Nat.add_mul_mod_self_left]

private lemma fits {n r a b t : ℕ} (hr : r ≤ 1) (ha : a < 2^n)
    (hb : b < 2^n) (ht : 3*n+4 ≤ t) : input n r a b < 2^(2*t) := by
  have h₁ := ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 2*n+1+r))
  have h₂ := pack_lt (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : n+1 ≠ 0))
    (pack_lt h₁ hb)
  exact h₂.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- Isolate the cross term. The low part contains the sentinel,
the lower square, and the sentinel times the high block. -/
theorem window {n a b : ℕ} (ha : a < 2^n) (hb : b < 2^n)
    (r i : ℕ) (hi : i < 2*n) :
    (input n r a b * input n r a b).testBit (4*n+4+r+i) = (a*b).testBit i := by
  let l := n+1
  let d := 2*n+1+r
  let s := 2*l+d+1
  let u := (1 + 2^l*a)^2 + 2^(l+d+1)*b
  have hs : 4*n+4+r = s := by unfold s l d;omega
  have h₀ : 1 < 2^l := one_lt_pow₀ (by decide) (by unfold l; omega)
  have e₁ : (1+2^l*a)^2 < 2^(2*l+d) := by
    have g := Nat.pow_lt_pow_left (pack_lt h₀ ha) (by decide : 2 ≠ 0)
    rw [← pow_mul] at g
    exact g.trans_le (Nat.pow_le_pow_right (by decide) (by unfold d;omega))
  have e₂ : 2^(l+d+1)*b < 2^(2*l+d) := by
    rw [show 2*l+d = l+d+1+n by unfold l;omega,pow_add _ _ n]
    exact Nat.mul_lt_mul_of_pos_left hb (by positivity)
  have hu : u < 2^s := by
    unfold u s
    rw [pow_succ 2 (2*l+d)]
    omega
  have high_eq : s+(d-1) = l+d+(l+d) := by unfold s d;omega
  have expand : input n r a b * input n r a b =
      u + 2^s*(a*b + 2^(d-1)*(b*b)) := by
    change (1+2^l*(a+2^d*b))*(1+2^l*(a+2^d*b)) = _
    rw [mul_add (2^s), ← mul_assoc (2^s) (2^(d-1)), ← pow_add, high_eq]
    unfold u s
    simp only [pow_add, pow_one, two_mul]
    ring
  rw [expand, hs, high hu (by omega), Nat.add_sub_cancel_left]
  exact low (by unfold d;omega)

private def proj (n r i : ℕ) : ℕ :=
  if i = 0 then 2*n+1
  else if i < n+1 then 2*n
  else if i < n+1+n then i-(n+1)
  else if i < n+1+(2*n+1+r) then 2*n
  else if i < n+1+(2*n+1+r)+n then n+(i-(n+1+(2*n+1+r)))
  else 2*n

private lemma proj_bound (n r i : ℕ) : proj n r i < 2*n+2 := by
  unfold proj
  split_ifs <;> omega

private lemma projected {n a b : ℕ} (ha : a < 2^n) (hb : b < 2^n)
    (r m i : ℕ) (hi : i < m) :
    (bitsOf n a ++ bitsOf n b ++ [false,true]).getD (proj n r i) false =
      (bitsOf m (input n r a b)).getD i false := by
  have la : (bitsOf n a).length = n := by simp [bitsOf]
  have le : (bitsOf n a ++ bitsOf n b).length = 2*n := by simp [bitsOf];omega
  have cf : (bitsOf n a ++ bitsOf n b ++ [false,true]).getD (2*n) false = false := by
    rw [rightD _ _ _ le.le,le,Nat.sub_self]; rfl
  have ct : (bitsOf n a ++ bitsOf n b ++ [false,true]).getD (2*n+1) false = true := by
    rw [rightD _ _ _ (by omega),le,Nat.add_sub_cancel_left]; rfl
  rw [show (bitsOf m (input n r a b)).getD i false = (input n r a b).testBit i from readFn hi]
  unfold proj input
  split
  · subst i
    rw [ct,low (by omega),Nat.testBit_zero]; rfl
  split
  · rw [cf,low (by omega),Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) (by omega))]
  rw [high (one_lt_pow₀ (by decide) (by omega)) (by omega)]
  split
  · rw [List.getD_append _ _ _ _ (by omega),List.getD_append _ _ _ _ (by omega),
      low (by omega)]
    exact readFn (by omega)
  split
  · rw [cf,low (by omega),Nat.testBit_lt_two_pow (ha.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [high (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)]
  split
  · rw [List.getD_append _ _ _ _ (by omega),rightD _ _ _ (by omega),la,
      Nat.add_sub_cancel_left,Nat.sub_sub]
    exact readFn (by omega)
  rw [cf,Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

private lemma copy (h : H1) {m n : ℕ} {K : Circuit} (hv : K.Valid m)
    (ρ : ℕ → ℕ) (hr : ∀ i < m, ρ i < n+2) :
    ∃ B : Circuit, B.Valid n ∧ B.gates.length = K.gates.length ∧
      ∀ x y : List Bool, x.length = n → y.length = m →
        (∀ i < m, (x ++ [false,true]).getD (ρ i) false = y.getD i false) →
        B.eval x = K.eval y := by
  obtain ⟨B,v,l,e⟩ := h m n ⟨[],[]⟩ K ρ (by simp [Circuit.Valid]) hv hr
  refine ⟨B,v,by simpa using l,?_⟩
  intro x y hx hy u
  exact e x y hx hy u

private def alt (t x : ℕ) := List.ofFn (fun i : Fin t => (x*x).testBit (2*i.val))

private def out (n t : ℕ) (i : Fin (2*n)) :=
  if i.val % 2 = 0 then 2*n+2+i.val/2 else t+(2*n+3+i.val/2)

/-- Staggering the high block by one bit makes the even square positions
return the other parity of product bits. -/
private lemma interleave {t n a b : ℕ} (ht : 3*n+4 ≤ t)
    (ha : a < 2^n) (hb : b < 2^n) (i : Fin (2*n)) :
    (alt t (input n 0 a b) ++ alt t (input n 1 a b)).getD (out n t i) false =
      (a*b).testBit i.val := by
  have l : (alt t (input n 0 a b)).length = t := List.length_ofFn
  unfold out
  split
  · rw [List.getD_append _ _ _ _ (by omega)]
    rw [show (alt t (input n 0 a b)).getD (2*n+2+i.val/2) false =
        (input n 0 a b * input n 0 a b).testBit (2*(2*n+2+i.val/2)) from readFn (by omega)]
    rw [show 2*(2*n+2+i.val/2) = 4*n+4+0+i.val by omega]
    exact window ha hb 0 _ i.isLt
  · rw [rightD _ _ _ (by omega),l,Nat.add_sub_cancel_left]
    rw [show (alt t (input n 1 a b)).getD (2*n+3+i.val/2) false =
        (input n 1 a b * input n 1 a b).testBit (2*(2*n+3+i.val/2)) from readFn (by omega)]
    rw [show 2*(2*n+3+i.val/2) = 4*n+4+1+i.val by omega]
    exact window ha hb 1 _ i.isLt

/-- Exact gate overhead at fixed widths. -/
theorem two_copies (h : H1) {t n : ℕ} (ht : 3*n+4 ≤ t) {K : Circuit}
    (hv : K.Valid (2*t)) (he : ∀ x : ℕ, x < 2^(2*t) → x % 2 = 1 →
      K.eval (bitsOf (2*t) x) = alt t x) :
    ∃ B : Circuit, B.Valid (2*n) ∧ B.gates.length = 2*K.gates.length ∧ Multiplies B n := by
  obtain ⟨A,va,la,ea⟩ := copy (n := 2*n) h hv (proj n 0) (fun i _ => proj_bound n 0 i)
  obtain ⟨D,vd,ld,ed⟩ := h _ _ A K (proj n 1) va hv (fun i _ => proj_bound n 1 i)
  have run_eq (a b : ℕ) (ha : a < 2^n) (hb : b < 2^n) :
      D.eval (bitsOf n a ++ bitsOf n b) =
        alt t (input n 0 a b) ++ alt t (input n 1 a b) := by
    have lx : (bitsOf n a ++ bitsOf n b).length = 2*n := by simp [bitsOf];omega
    rw [ed _ _ lx (by simp [bitsOf]) (projected ha hb 1 (2*t)),
        ea _ _ lx (by simp [bitsOf]) (projected ha hb 0 (2*t)),
        he _ (fits (by decide) ha hb ht) (input_odd ..),
        he _ (fits (by decide) ha hb ht) (input_odd ..)]
  have dl : D.outs.length = t+t := by
    have e := congrArg List.length (run_eq 0 0 (by positivity) (by positivity))
    simpa only [eval_length,alt,List.length_append,List.length_ofFn] using e
  obtain ⟨B,vb,lb,eb⟩ := select vd (out n t) (by intro i; rw [dl]; unfold out; split <;> omega)
  refine ⟨B,vb,by omega,?_⟩
  intro a b ha hb
  rw [eb,run_eq a b ha hb]
  exact congrArg List.ofFn (funext (interleave ht ha hb))

/-- Conversely, input duplication and output selection require no gates. -/
theorem necessary (h : type_of% @OMA.S_integer_mult_linear_circuits.main) : H2 := by
  obtain ⟨C,N,H⟩ := h
  refine ⟨C*2,N,?_⟩
  intro t ht _
  obtain ⟨K,vk,lk,ek⟩ := H (2*t) (by omega)
  let ρ := fun i : ℕ => if i < 2*t then i else i-2*t
  obtain ⟨A,va,la,ea⟩ := copy (n := 2*t) H1_holds vk ρ
    (by intro i hi; unfold ρ; split <;> omega)
  have sq (x : ℕ) (hx : x < 2^(2*t)) :
      A.eval (bitsOf (2*t) x) = bitsOf (2*(2*t)) (x*x) := by
    let L := bitsOf (2*t) x
    have l : L.length = 2*t := List.length_ofFn
    have u : ∀ i < 2*(2*t), (L ++ [false,true]).getD (ρ i) false = (L ++ L).getD i false := by
      intro i hi
      unfold ρ
      split
      · rw [List.getD_append _ _ _ _ (by omega),List.getD_append _ _ _ _ (by omega)]
      · rw [List.getD_append _ _ _ _ (by omega),rightD _ _ _ (by omega),l]
    exact (ea L (L ++ L) l (by simp [l];omega) u).trans (ek x x hx hx)
  have al : A.outs.length = 2*(2*t) := by
    have g := congrArg List.length (sq 0 (by positivity))
    simpa only [eval_length,bitsOf,List.length_ofFn] using g
  obtain ⟨B,vb,lb,eb⟩ := select va (fun i : Fin t => 2*i.val) (by intro i; rw [al]; omega)
  refine ⟨B,vb,by rw [lb,la,mul_assoc]; exact lk,?_⟩
  intro x hx _
  rw [eb,sq x hx]
  refine congrArg List.ofFn (funext fun i => ?_)
  exact readFn (by omega)

section LowerBound
open Finset

/-- For every input index, a pair differing only there makes some wire
in T change, while all the wires of E remain fixed. The pair can vary
with the index. -/
private def covers (n m : ℕ) (G : List Gate) (E T : Finset ℕ) : Prop :=
  ∀ i < n, ∃ x y : List Bool, x.length = m ∧ y.length = m ∧
    (∀ j, j ≠ i → x.getD j false = y.getD j false) ∧
    (∀ j ∈ E, (run G x).getD j false = (run G y).getD j false) ∧
    ∃ j ∈ T, (run G x).getD j false ≠ (run G y).getD j false

private lemma last_step (G : List Gate) (g : Gate) (x : List Bool) :
    run (G ++ [g]) x = run G x ++ [g.eval (run G x)] := by
  simp [run, List.foldl_append]

private lemma past {G : List Gate} {g : Gate} {x : List Bool} {m j : ℕ}
    (lx : x.length = m) (hj : j ≠ m + G.length) :
    (run (G ++ [g]) x).getD j false = (run G x).getD j false := by
  rw [last_step]
  by_cases b : j < (run G x).length
  · exact List.getD_append _ _ _ _ b
  have l := run_length G x
  have u : (run G x ++ [g.eval (run G x)]).length ≤ j := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none u,
    List.getElem?_eq_none (le_of_not_gt b)]

private lemma last_read {G : List Gate} {g : Gate} {x : List Bool} {m : ℕ}
    (lx : x.length = m) :
    (run (G ++ [g]) x).getD (m+G.length) false = g.eval (run G x) := by
  rw [last_step,rightD _ _ _ (by rw [run_length,lx]),run_length,lx,Nat.sub_self]
  rfl

private lemma back {n m : ℕ} {G : List Gate} {g : Gate} {E T : Finset ℕ}
    (h : covers n m (G ++ [g]) E T) :
    ∃ U : Finset ℕ, covers n m G (E.erase (m+G.length)) U ∧
      U.card + E.card ≤ T.card + (E.erase (m+G.length)).card + 1 := by
  let z := m+G.length
  have aux (U : Finset ℕ) (sub : T.erase z ⊆ U)
      (step : z ∈ T → z ∉ E → g.wires.toFinset ⊆ U) :
      covers n m G (E.erase z) U := by
    intro i hi
    obtain ⟨x,y,lx,ly,d,e,j,hj,t⟩ := h i hi
    refine ⟨x,y,lx,ly,d,?_,?_⟩
    · intro k hk
      obtain ⟨ne,mem⟩ := mem_erase.mp hk
      have u := e k mem
      rwa [past lx ne,past ly ne] at u
    by_cases q : j = z
    · subst j
      have he : z ∉ E := fun u => t (e z u)
      unfold z at t
      rw [last_read lx,last_read ly] at t
      by_contra! hno
      apply t
      have hv (k : ℕ) (hk : k ∈ g.wires) := hno k (step hj he (List.mem_toFinset.mpr hk))
      cases g <;> simp [Gate.wires] at hv <;> simp [Gate.eval,hv]
    · rw [past lx q,past ly q] at t
      exact ⟨j,sub (mem_erase.mpr ⟨q,hj⟩),t⟩
  by_cases h₁ : z ∈ T ∧ z ∉ E
  · refine ⟨T.erase z ∪ g.wires.toFinset,
      aux _ subset_union_left (fun _ _ => subset_union_right),?_⟩
    have s : g.wires.toFinset.card ≤ 2 := by
      exact (List.toFinset_card_le _).trans (by cases g <;> simp [Gate.wires])
    have u := card_union_le (T.erase z) g.wires.toFinset
    have v := card_pos.mpr (show T.Nonempty from ⟨z,h₁.1⟩)
    change _ ≤ T.card + (E.erase z).card + 1
    rw [erase_eq_of_notMem h₁.2]
    rw [card_erase_of_mem h₁.1] at u
    omega
  · refine ⟨T,aux _ (erase_subset _ _) (fun a b => False.elim (h₁ ⟨a,b⟩)),?_⟩
    have := card_le_card (show E ⊆ insert z (E.erase z) by
      intro i hi; by_cases g : i = z <;> simp [g,hi])
    have q := card_insert_le z (E.erase z)
    change _ ≤ T.card + (E.erase z).card + 1
    omega

private lemma fanin {n m : ℕ} (G : List Gate) (E T : Finset ℕ)
    (bound : ∀ j ∈ E, m ≤ j ∧ j < m + G.length)
    (h : covers n m G E T) : n + E.card ≤ T.card + G.length := by
  induction G using List.reverseRecOn generalizing E T with
  | nil =>
    have sub : range n ⊆ T := by
      intro i hi
      obtain ⟨x,y,_,_,d,_,j,hj,t⟩ := h i (mem_range.mp hi)
      have eq : j = i := Classical.byContradiction fun ne => t (d j ne)
      exact eq ▸ hj
    have e : E = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => by
      have q := bound j hj
      simp at q
      omega
    rw [e,card_empty,add_zero,List.length_nil,add_zero,← card_range n]
    exact card_le_card sub
  | append_singleton G g ih =>
    obtain ⟨U,u,a⟩ := back h
    have b := ih _ _ (by
      intro j hj
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      have q := bound j mem
      simp at q
      omega) u
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

private lemma spike {n i : ℕ} (hi : i+1 < 2*n) :
    ∃ a b : ℕ, a < 2^n ∧ b < 2^n ∧ a*b = 2^i := by
  refine ⟨2^(i/2),2^(i-i/2),?_,?_,?_⟩
  · exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact Nat.pow_lt_pow_right (by decide) (by omega)
  · rw [← pow_add,Nat.add_sub_of_le (by omega)]

private lemma active {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (hi : i < 2*n) :
    ∃ a b : ℕ, a < 2^n ∧ b < 2^n ∧ (a*b).testBit i = true := by
  by_cases u : i+1 < 2*n
  · obtain ⟨a,b,h,g,e⟩ := spike u
    exact ⟨a,b,h,g,by rw [e,Nat.testBit_two_pow]; simp⟩
  have hf : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  let z := 2^n-1
  have eq : 2^i * 2 = 2^n * 2^n := by
    rw [← pow_succ,← pow_add,show i+1=n+n by omega]
  have hz : z < 2^n := by unfold z;omega
  have low : 2^i ≤ z*z := by
    have q : 2^n = z+1 := by unfold z;omega
    rw [q] at eq hf
    nlinarith
  have high : z*z < 2^i*2 := by rw [eq]; exact Nat.mul_lt_mul_of_lt_of_lt hz hz
  have h : 1 ≤ z*z / 2^i := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa)
  have g : z*z / 2^i < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rwa [mul_comm 2])
  exact ⟨z,z,hz,hz,by rw [Nat.testBit_eq_decide_div_mod_eq,
    show z*z / 2^i = 1 by omega]; rfl⟩

private def start (n a b : ℕ) := (bitsOf n a ++ bitsOf n b) ++ [false,true]

private lemma left_bit {n j : ℕ} (a b : ℕ) (hj : j < n) :
    (start n a b).getD j false = a.testBit j := by
  unfold start
  rw [List.getD_append _ _ _ _ (by simp [bitsOf];omega),
    List.getD_append _ _ _ _ (by simpa [bitsOf])]
  exact readFn hj

private lemma right_bit {n j : ℕ} (a b : ℕ) (hj : n ≤ j) (h : j < 2*n) :
    (start n a b).getD j false = b.testBit (j-n) := by
  unfold start
  rw [List.getD_append _ _ _ _ (by simp [bitsOf];omega),
    rightD _ _ _ (by simpa [bitsOf]),show (bitsOf n a).length = n from List.length_ofFn]
  exact readFn (by omega)

private lemma fixed_bit {n j : ℕ} (a b : ℕ) (hj : 2*n ≤ j) :
    (start n a b).getD j false = [false,true].getD (j-2*n) false := by
  have l : (bitsOf n a ++ bitsOf n b).length = 2*n := by simp [bitsOf];omega
  unfold start
  rw [rightD _ _ _ (by omega),l]

private lemma start_len (n a b : ℕ) : (start n a b).length = 2*n+2 := by
  simp [start,bitsOf]; omega

private lemma observe {n : ℕ} {K : Circuit} (e : Multiplies K n)
    (w : ℕ → ℕ) (hw : ∀ i, w i = K.outs.getD i 0) (i : ℕ) (hi : i < 2*n)
    (a b : ℕ) (ha : a < 2^n) (hb : b < 2^n) :
    (run K.gates (start n a b)).getD (w i) false = (a*b).testBit i := by
  have l : K.outs.length = 2*n := by
    rw [← eval_length K (bitsOf n a ++ bitsOf n b),e a b ha hb]
    exact List.length_ofFn
  have t : (K.eval (bitsOf n a ++ bitsOf n b)).getD i false = (a*b).testBit i := by
    rw [e a b ha hb]
    exact readFn hi
  rw [hw,List.getD_eq_getElem K.outs 0 (by omega)]
  rw [List.getD_eq_getElem _ _ (by rw [eval_length];omega)] at t
  unfold Circuit.eval at t
  rw [List.getElem_map] at t
  exact t

private lemma fresh {n : ℕ} {K : Circuit} (hn : 2 ≤ n) (e : Multiplies K n)
    (w : ℕ → ℕ) (hw : ∀ i, w i = K.outs.getD i 0) (i : ℕ) (hi : i < 2*n) :
    2*n+2 ≤ w i := by
  by_contra! h
  have free (a b : ℕ) (ha : a < 2^n) (hb : b < 2^n) :
      (start n a b).getD (w i) false = (a*b).testBit i := by
    rw [← observe e w hw i hi a b ha hb,unchanged _ _ (by rw [start_len];omega)]
  have h₀ : 0 < 2^n := by positivity
  have h₁ : 2^n-1 < 2^n := by omega
  by_cases l : w i < n
  · have t := free _ _ h₁ h₀
    rw [left_bit _ _ l,Nat.testBit_two_pow_sub_one,mul_zero,Nat.zero_testBit] at t
    simp [l] at t
  by_cases r : w i < 2*n
  · have t := free _ _ h₀ h₁
    rw [right_bit _ _ (by omega) r,Nat.testBit_two_pow_sub_one,zero_mul,Nat.zero_testBit] at t
    simp [show w i - n < n by omega] at t
  obtain ⟨a,b,ha,hb,p⟩ := active hn i hi
  have g := free a b ha hb
  have t := free 0 0 h₀ h₀
  rw [fixed_bit _ _ (by omega),p] at g
  rw [fixed_bit _ _ (by omega),zero_mul,Nat.zero_testBit,g] at t
  contradiction

private lemma flip (n i : ℕ) (hi : i < 2*n) :
    ∃ a b c d : ℕ, a < 2^n ∧ b < 2^n ∧ c < 2^n ∧ d < 2^n ∧
      a*b = 0 ∧ c*d = 2^(n-1) ∧
      ∀ j, j ≠ i → (start n a b).getD j false = (start n c d).getD j false := by
  have h (u : ℕ) (hu : u < n) : 2^u < 2^n := Nat.pow_lt_pow_right (by decide) hu
  by_cases l : i < n
  · refine ⟨0,2^(n-1-i),2^i,2^(n-1-i),by positivity,h _ (by omega),h _ l,
      h _ (by omega),zero_mul _,by rw [← pow_add, Nat.add_sub_of_le (by omega)],?_⟩
    intro j hj
    by_cases s : j < n
    · rw [left_bit _ _ s,left_bit _ _ s,Nat.zero_testBit,Nat.testBit_two_pow]
      simp [Ne.symm hj]
    by_cases t : j < 2*n
    · rw [right_bit _ _ (by omega) t,right_bit _ _ (by omega) t]
    rw [fixed_bit _ _ (by omega),fixed_bit _ _ (by omega)]
  · refine ⟨2^(n-1-(i-n)),0,2^(n-1-(i-n)),2^(i-n),h _ (by omega),by positivity,
      h _ (by omega),h _ (by omega),mul_zero _,by rw [← pow_add,Nat.sub_add_cancel (by omega)],?_⟩
    intro j hj
    by_cases s : j < n
    · rw [left_bit _ _ s,left_bit _ _ s]
    by_cases t : j < 2*n
    · rw [right_bit _ _ (by omega) t,right_bit _ _ (by omega) t,Nat.zero_testBit,Nat.testBit_two_pow]
      simp [show i-n ≠ j-n by omega]
    rw [fixed_bit _ _ (by omega),fixed_bit _ _ (by omega)]

/-- Every input can change the bit n-1 alone. Running the fan-in count
backwards, none of the other output gates can contribute to that count.
They are pairwise distinct and all of them must be paid for. -/
theorem lower_bound {n : ℕ} (hn : 2 ≤ n) {K : Circuit} (v : K.Valid (2*n))
    (e : Multiplies K n) : 4*n ≤ K.gates.length + 2 := by
  let w := fun i => K.outs.getD i 0
  have hw : ∀ i, w i = K.outs.getD i 0 := fun _ => rfl
  have obs := observe e w hw
  have sep (i j : ℕ) (hi : i < j) (hj : j < 2*n) : w i ≠ w j := by
    obtain ⟨a,b,ha,hb,g⟩ := spike (show i+1 < 2*n by omega)
    intro eq
    have t := obs i (by omega) a b ha hb
    rw [eq,obs j hj a b ha hb,g,Nat.testBit_two_pow,Nat.testBit_two_pow] at t
    simp [hi.ne] at t
  let S := (range (2*n)).erase (n-1)
  let E := S.image w
  have mem (j : ℕ) (hj : j ∈ S) : j < 2*n := mem_range.mp (mem_erase.mp hj).2
  have inj : Set.InjOn w ↑S := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (sep i j h (mem j hj) eq)
    · exact h
    · exact False.elim (sep j i h (mem i hi) eq.symm)
  have bound : ∀ j ∈ E, 2*n+2 ≤ j ∧ j < 2*n+2+K.gates.length := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    refine ⟨fresh hn e w hw i (mem i hi),v.2 _ ?_⟩
    have l : K.outs.length = 2*n := by
      rw [← eval_length K (bitsOf n 0 ++ bitsOf n 0),e 0 0 (by positivity) (by positivity)]
      exact List.length_ofFn
    rw [hw,List.getD_eq_getElem _ _ (by rw [l];exact mem i hi)]
    exact List.getElem_mem _
  have work : covers (2*n) (2*n+2) K.gates E {w (n-1)} := by
    intro i hi
    obtain ⟨a,b,c,d,ha,hb,hc,hd,p,q,agree⟩ := flip n i hi
    refine ⟨_,_,start_len n a b,start_len n c d,agree,?_,w (n-1),by simp,?_⟩
    · intro j hj
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
      rw [obs r (mem r hr) a b ha hb,obs r (mem r hr) c d hc hd,p,q,
        Nat.zero_testBit,Nat.testBit_two_pow]
      simp [Ne.symm (mem_erase.mp hr).1]
    · rw [obs _ (by omega) a b ha hb,obs _ (by omega) c d hc hd,p,q,
        Nat.zero_testBit,Nat.testBit_two_pow]
      simp
  have total := fanin _ _ _ bound work
  have ce : E.card = 2*n-1 := by
    unfold E
    rw [card_image_of_injOn inj]
    unfold S
    rw [card_erase_of_mem (mem_range.mpr (by omega)),card_range]
  rw [ce,card_singleton] at total
  omega

end LowerBound

theorem main : H1 → H2 → type_of% @OMA.S_integer_mult_linear_circuits.main := by
  rintro h ⟨C,T,H⟩
  refine ⟨16*C,max 4 T,?_⟩
  intro n hn
  let m := 3*n+4
  let t := 2^(Nat.log 2 m + 1)
  have lm : m < t := Nat.lt_pow_succ_log_self (by decide) m
  have um : t ≤ 2*m := by
    unfold t
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by unfold m;omega))
  unfold m at lm um
  obtain ⟨K,v,l,e⟩ := H t (by omega) ⟨_,rfl⟩
  obtain ⟨B,vb,lb,eb⟩ := two_copies h lm.le v e
  refine ⟨B,vb,?_,eb⟩
  rw [lb]
  calc
    _ ≤ 2 * (C * (8*n)) := by gcongr; exact l.trans (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

theorem iff_alt : (type_of% @OMA.S_integer_mult_linear_circuits.main) ↔ H2 :=
  ⟨necessary, main H1_holds⟩

end OMA.R_integer_mult_linear_circuits_R1
