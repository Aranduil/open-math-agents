import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1

-- Credit: @damred

/-!
For any sufficiently large n that is a power of two, choose 2^r = 2n.
All Boolean tables of this length have circuits with 5 * 2^r - 4 gates.
Their serialized lengths respect the cubic budget and the fixed input
padding fits inside the stream length limit. We use only the space bound
on the scanner, so the two polynomial-time hypotheses are unnecessary.
-/

namespace GateCode

def lookup (a : List Bool) (i : Nat) : Bool := (a[i]?).getD false

def gate (a : List Bool) (p : Nat × Nat) : List Bool :=
  a ++ [!(lookup a p.1 && lookup a p.2)]

def execute (a : List Bool) (g : List (Nat × Nat)) : List Bool := g.foldl gate a

def evalWire (w : Nat) (bits a : List Bool) : List Bool :=
  let read := fun start : Nat =>
    ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
  (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
    let x := (wires[read (2 * w * g)]?).getD false
    let y := (wires[read (2 * w * g + w)]?).getD false
    wires ++ [!(x && y)]) a

end GateCode
namespace GateCode

/- A leaf writes a constant with one gate. An internal node evaluates both
subtrees and selects one of their outputs with four more gates. -/

private theorem gate_length (a : List Bool) (p : Nat × Nat) :
    (gate a p).length = a.length + 1 := by simp [gate]

private theorem at_gate (a : List Bool) (p : Nat × Nat) (i : Nat)
    (hi : i = a.length) :
    lookup (gate a p) i = !(lookup a p.1 && lookup a p.2) := by
  subst i
  simp [gate, lookup]

private theorem before_gate (a : List Bool) (p : Nat × Nat) (i : Nat)
    (hi : i < a.length) : lookup (gate a p) i = lookup a i := by
  unfold gate lookup
  rw [List.getElem?_append_left hi]

private theorem wires_len (a : List Bool) (g : List (Nat × Nat)) :
    (execute a g).length = a.length + g.length := by
  induction g generalizing a with
  | nil => simp [execute]
  | cons p g ih =>
    change (execute (gate a p) g).length = _
    rw [ih, gate_length, List.length_cons]
    omega

private theorem preserve (a : List Bool) (g : List (Nat × Nat))
    (i : Nat) (hi : i < a.length) : lookup (execute a g) i = lookup a i := by
  induction g generalizing a with
  | nil => rfl
  | cons p g ih =>
    change lookup (execute (gate a p) g) i = _
    rw [ih _ (by rw [gate_length]; omega), before_gate _ _ _ hi]

private theorem output (a : List Bool) (h : 0 < a.length) :
    a.getLastD false = lookup a (a.length - 1) := by
  have aux (b : Bool) (l : List Bool) (hl : 0 < l.length) :
      l.getLastD b = lookup l (l.length - 1) := by
    induction l generalizing b with
    | nil => simp at hl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        rw [List.getLastD_cons, ih x (by simp)]
        rfl
  exact aux false a h

private def mux (s l r k : Nat) : List (Nat × Nat) :=
  [(s,s), (k,l), (s,r), (k+1,k+2)]

private theorem mux_value (a : List Bool) (s l r k : Nat)
    (hk : k = a.length) (hs : s < k) (hl : l < k) (hr : r < k) :
    lookup (execute a (mux s l r k)) (k+3) =
       cond (lookup a s) (lookup a r) (lookup a l) := by
  simp only [mux, execute, List.foldl_cons, List.foldl_nil]
  rw [at_gate _ _ _ (by simp only [gate_length]; omega)]
  simp only
  rw [before_gate _ _ (k+1) (by simp only [gate_length]; omega),
      at_gate _ _ (k+1) (by simp only [gate_length]; omega),
      at_gate _ _ (k+2) (by simp only [gate_length]; omega)]
  simp only
  rw [at_gate _ _ k hk, before_gate _ _ l (by omega),
      before_gate _ _ s (by rw [gate_length]; omega), before_gate _ _ s (by omega),
      before_gate _ _ r (by rw [gate_length]; omega), before_gate _ _ r (by omega)]
  cases lookup a s <;> cases lookup a l <;> cases lookup a r <;> rfl

private def Matches (a w : List Bool) (s : Nat) : Prop :=
  lookup w 0 = false ∧ lookup w 1 = true ∧
  ∀ i, i < a.length → lookup w (s+i) = lookup a i

end GateCode
namespace GateCode
private theorem build_tree (m s k : Nat) (hs : s+m ≤ k) (hk : 2 ≤ k)
    (f : List Bool → Bool) :
    ∃ g : List (Nat × Nat),
      g.length + 4 = 5 * 2 ^ m ∧
      (∀ p ∈ g, p.1 < k + g.length ∧ p.2 < k + g.length) ∧
      ∀ a w : List Bool, a.length = m → w.length = k → Matches a w s →
        lookup (execute w g) (k + g.length - 1) = f a := by
  induction m generalizing s k f with
  | zero =>
    let j : Nat := if f [] then 0 else 1
    refine ⟨[(j,j)], rfl, ?_, ?_⟩
    · have h : j ≤ 1 := by unfold j; split <;> omega
      intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      simp only [List.length_cons, List.length_nil]
      omega
    · intro a w ha hw h
      have : a = [] := List.eq_nil_of_length_eq_zero ha
      subst a
      change lookup (gate w (j,j)) (k+1-1) = _
      rw [at_gate _ _ _ (by omega)]
      cases e : f [] <;> simp [j, e, h.1, h.2.1]
  | succ m ih =>
    obtain ⟨p,hp,hpc,hpf⟩ := ih (s+1) k (by omega) hk (fun v => f (false :: v))
    obtain ⟨q,hq,hqc,hqf⟩ := ih (s+1) (k+p.length) (by omega) (by omega)
      (fun v => f (true :: v))
    let l := k + p.length - 1
    let t := k + p.length + q.length
    let r := t-1
    let g := p ++ q ++ mux s l r t
    have hg : g.length = p.length + q.length + 4 := by simp [g, mux, Nat.add_assoc]
    have hl : l < t := by unfold l t; omega
    have hr : r < t := by unfold r t; omega
    refine ⟨g, ?_, ?_, ?_⟩
    · rw [hg, Nat.pow_succ]
      omega
    · intro u hu
      simp only [g, List.mem_append] at hu
      have hkt : k+g.length=t+4 := by unfold t; omega
      rcases hu with (h|h)|h
      · have := hpc u h
        omega
      · have := hqc u h
        omega
      · simp only [mux, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl <;> simp only <;> omega
    · intro a w ha hw h
      cases a with
      | nil => simp at ha
      | cons x a =>
        simp only [List.length_cons] at ha
        have hx := h.2.2 0 (by simp)
        change lookup w s = x at hx
        have m1 : Matches a w (s+1) := by
          refine ⟨h.1,h.2.1,?_⟩
          intro i hi
          rw [show s + 1 + i = s + (i+1) by omega]
          exact h.2.2 (i+1) (by simp; omega)
        have hw' : (execute w p).length = k+p.length := by rw [wires_len, hw]
        have m2 : Matches a (execute w p) (s+1) := by
          refine ⟨(preserve _ _ _ (by omega)).trans h.1,
            (preserve _ _ _ (by omega)).trans h.2.1,?_⟩
          intro i hi
          exact (preserve _ _ _ (by omega)).trans (m1.2.2 i hi)
        let z := execute (execute w p) q
        have hz : t = z.length := by unfold z t; rw [wires_len,hw']
        have z0 : lookup z l = f (false :: a) :=
          (preserve (execute w p) q l (by unfold l; omega)).trans
            (hpf a w (by omega) hw m1)
        have z1 : lookup z r = f (true :: a) := hqf a _ (by omega) hw' m2
        have zx : lookup z s = x :=
          (preserve (execute w p) q s (by omega)).trans
            ((preserve w p s (by omega)).trans hx)
        have hg' : execute w g = execute z (mux s l r t) := by
          simp only [g,z,execute,List.foldl_append]
        rw [hg', show k+g.length-1 = t+3 by unfold t; omega, mux_value z s l r t hz
            (by unfold t; omega) hl hr, z0,z1,zx]
        cases x <;> rfl
end GateCode

namespace GateCode

/- Write each input index in exactly w bits, most significant bit first. -/
private def serialWord : Nat → Nat → List Bool
  | 0, _ => []
  | w+1, n => serialWord w (n/2) ++ [decide (n%2 = 1)]

private theorem serial_length (w n : Nat) : (serialWord w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => rw [serialWord, List.length_append, ih]; rfl

private theorem serial_decode (w n : Nat) (hn : n < 2 ^ w) :
    (serialWord w n).foldl (fun j b => 2 * j + cond b 1 0) 0 = n := by
  induction w generalizing n with
  | zero =>
    rw [Nat.pow_zero] at hn
    have e : n = 0 := by omega
    subst n
    rfl
  | succ w ih =>
    rw [Nat.pow_succ] at hn
    rw [serialWord, List.foldl_append, ih (n/2) (by omega), List.foldl_cons, List.foldl_nil]
    by_cases h : n%2 = 1
    · simp only [decide_eq_true h, cond_true]
      omega
    · simp only [decide_eq_false h, cond_false]
      omega

private def serialRead (w : Nat) (c : List Bool) (start : Nat) : Nat :=
  ((c.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0

private def serialStep (w : Nat) (c a : List Bool) (i : Nat) : List Bool :=
  gate a (serialRead w c (2*w*i), serialRead w c (2*w*i+w))

private theorem serial_offset {w : Nat} {s : List Bool} (hs : s.length = 2*w)
    (c : List Bool) (j : Nat) : serialRead w (s ++ c) (2*w+j) = serialRead w c j := by
  unfold serialRead
  rw [← List.drop_drop, List.drop_left' hs]

private theorem serial_shift {w : Nat} {s : List Bool} (hs : s.length = 2*w)
    (c : List Bool) :
    (fun a i => serialStep w (s ++ c) a (Nat.succ i)) = serialStep w c := by
  funext a i
  unfold serialStep
  rw [Nat.mul_succ, Nat.add_comm (2*w*i) (2*w), Nat.add_assoc,
    serial_offset hs, serial_offset hs]

private theorem serial_cons {w : Nat} (hw : 0 < w) (p : Nat × Nat)
    (hp : p.1 < 2 ^ w ∧ p.2 < 2 ^ w) (a c : List Bool) {n : Nat}
    (hc : c.length = 2*w*n) :
    evalWire w ((serialWord w p.1 ++ serialWord w p.2) ++ c) a =
      evalWire w c (gate a p) := by
  let s := serialWord w p.1 ++ serialWord w p.2
  have hs : s.length = 2*w := by
    rw [List.length_append, serial_length, serial_length]
    omega
  have first : serialStep w (s ++ c) a 0 = gate a p := by
    dsimp only [s, serialStep, serialRead]
    rw [List.append_assoc, Nat.mul_zero, Nat.zero_add, List.drop_zero,
      List.take_left' (serial_length w p.1), List.drop_left' (serial_length w p.1),
      List.take_left' (serial_length w p.2), serial_decode _ _ hp.1, serial_decode _ _ hp.2]
  have pos : 0 < 2*w := by omega
  have hsc : (s ++ c).length = 2*w*(n+1) := by
    rw [List.length_append, hs, hc, Nat.mul_succ, Nat.add_comm]
  change (List.range ((s ++ c).length / (2*w))).foldl (serialStep w (s ++ c)) a =
    (List.range (c.length / (2*w))).foldl (serialStep w c) (gate a p)
  rw [hsc, hc, Nat.mul_div_cancel_left _ pos, Nat.mul_div_cancel_left _ pos,
    List.range_succ_eq_map, List.foldl_cons, first, List.foldl_map, serial_shift hs]

theorem encode (w : Nat) (hw : 0 < w) (g : List (Nat × Nat))
    (ok : ∀ p ∈ g, p.1 < 2 ^ w ∧ p.2 < 2 ^ w) :
    ∃ c : List Bool, c.length = 2 * w * g.length ∧
      ∀ a : List Bool, evalWire w c a = execute a g := by
  induction g with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    intro a
    change (List.range (0 / (2*w))).foldl (serialStep w []) a = a
    rw [Nat.zero_div]
    rfl
  | cons p g ih =>
    obtain ⟨c,hc,he⟩ := ih (fun q hq => ok q (List.mem_cons_of_mem _ hq))
    refine ⟨(serialWord w p.1 ++ serialWord w p.2) ++ c, ?_, ?_⟩
    · rw [List.length_append, List.length_append, serial_length, serial_length,
        hc, List.length_cons, Nat.mul_succ]
      omega
    · intro a
      rw [serial_cons hw p (ok p (List.mem_cons_self)) a c hc, he]
      rfl

end GateCode

namespace ShortTables

private def words : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).map (List.cons false) ++ (words n).map (List.cons true)

private def shortWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => words (n + 1) ++ shortWords n

private theorem mem_words (n : Nat) (x : List Bool) :
    x ∈ words n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [words]
  | succ n ih =>
    cases x with
    | nil => simp [words]
    | cons b x => cases b <;> simp [words, ih]

private theorem mem_shortWords (n : Nat) (x : List Bool) (hx : x.length ≤ n) :
    x ∈ shortWords n := by
  induction n with
  | zero => simpa [shortWords] using hx
  | succ n ih =>
    rw [shortWords, List.mem_append, mem_words]
    exact (Nat.eq_or_lt_of_le hx).imp_right (fun h => ih (Nat.le_of_lt_succ h))

private theorem count_words (n : Nat) : (words n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words, List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ]
    omega

private theorem count_shortWords (n : Nat) : (shortWords n).length + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shortWords, List.length_append, count_words, Nat.pow_succ 2 (n + 1)]
    omega

private theorem map_distinct (f : List Bool → List Bool) (l : List (List Bool))
    (hl : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
      exact ha ((hinj x (List.mem_cons_of_mem _ hx) a List.mem_cons_self he) ▸ hx)
    · exact ih ht (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx)
        y (List.mem_cons_of_mem _ hy))

private theorem words_distinct (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    have h (b : Bool) : ((words n).map (List.cons b)).Nodup :=
      map_distinct _ _ ih (fun _ _ _ _ he => (List.cons.inj he).2)
    refine ⟨h false, h true, ?_⟩
    intro x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    simp

theorem collide (m b : Nat) (f : List Bool → List Bool)
    (bound : ∀ x : List Bool, x.length = m → (f x).length ≤ b) (h : b+1 < m) :
    ∃ x y : List Bool, x.length = m ∧ y.length = m ∧ x ≠ y ∧ f x = f y := by
  apply Classical.byContradiction
  intro hn
  have hd : ((words m).map f).Nodup := by
    apply map_distinct f _ (words_distinct m)
    intro x hx y hy he
    exact Classical.byContradiction fun hne =>
      hn ⟨x, y, (mem_words m x).mp hx, (mem_words m y).mp hy, hne, he⟩
  have hs : (words m).map f ⊆ shortWords b := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact mem_shortWords b _ (bound x ((mem_words m x).mp hx))
  have hl := hd.length_le_of_subset hs
  rw [List.length_map, count_words] at hl
  have hu := count_shortWords b
  have hp := Nat.pow_lt_pow_right (a := 2) (by decide) h
  omega

end ShortTables
namespace GateCode

private def runBits (c a : List Bool) : Bool :=
  let w := 4 * (a.length + 1)
  if c.length % (2 * w) = 0 then (evalWire w c (false :: true :: a)).getLastD false
  else false

private theorem realize (n r : Nat) (hn : 32 ≤ n) (hr : 2^r = n*2)
    (f : List Bool → Bool) :
    ∃ c : List Bool, c.length ≤ (r + 1) * n ^ 3 ∧
      ∀ a : List Bool, a.length = r → runBits c a = f a := by
  let w := 4 * (r+1)
  obtain ⟨g,hl,hb,he⟩ := build_tree r 2 (2+r) (by omega) (by omega) f
  have cap : 2 + r + g.length ≤ 2 ^ w := by
    have hu := Nat.pow_le_pow_right (n := 2) (by decide)
      (show r+4 ≤ w by unfold w; omega)
    rw [Nat.pow_add, show 2^4 = (16 : Nat) by rfl] at hu
    have := Nat.lt_two_pow_self (n := r)
    omega
  obtain ⟨c,hc,hw⟩ := encode w (by unfold w; omega) g (fun p h =>
    ⟨Nat.lt_of_lt_of_le (hb p h).1 cap, Nat.lt_of_lt_of_le (hb p h).2 cap⟩)
  refine ⟨c, ?_, ?_⟩
  · have size : 8 * g.length ≤ n ^ 3 := by
      have hsq := Nat.pow_le_pow_left hn 2
      have h := Nat.mul_le_mul_right n (show 1024 ≤ n^2 from hsq)
      rw [show (3:Nat) = 2+1 by rfl, Nat.pow_succ]
      omega
    rw [hc, show 2*w = (r+1)*8 by unfold w; omega, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ size
  · intro a ha
    have m : Matches a (false :: true :: a) 2 := by
      refine ⟨rfl,rfl,?_⟩
      intro i _
      rw [Nat.add_comm]
      rfl
    have len : (false :: true :: a).length = 2 + r := by
      simp only [List.length_cons]; omega
    have ok : c.length % (2*w) = 0 := by rw [hc, Nat.mul_mod_right]
    unfold runBits
    rw [ha]
    change (if c.length % (2*w) = 0 then (evalWire w c (false :: true :: a)).getLastD false
      else false) = f a
    rw [if_pos ok, hw, output _ (by rw [wires_len, len]; omega), wires_len, len]
    exact he a _ ha len m

/- Choose the table length to be twice n. The padded stream fits into 2^n,
but the 2^(2n) tables outnumber all states using at most n+2 bits. -/
theorem streaming (scan : Nat → List Bool → List Bool)
    (bound : ∀ n t, t.length ≤ 2 ^ n → (scan n t).length ≤ (n + 1) ^ 1 + 1)
    (N : Nat) :
    ∃ n r : Nat, N ≤ n ∧ r + r ≤ n ∧
      ∃ x y : List Bool, x.length = 2 ^ r ∧ y.length = 2 ^ r ∧ x ≠ y ∧
        (∃ c : List Bool, c.length ≤ (r + 1) * n ^ 3 ∧ ∀ a : List Bool, a.length = r →
          runBits c a = (x[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false) ∧
        scan n (List.replicate (31 * 2 ^ r) false ++ x) =
        scan n (List.replicate (31 * 2 ^ r) false ++ y) := by
  let n : Nat := 2 ^ (N+5)
  let r := N+6
  have hn : 32*(N+1) ≤ n := by
    have h := Nat.mul_le_mul_right 32 (Nat.lt_two_pow_self (n := N))
    unfold n
    rw [Nat.pow_add,show 2^5 = (32:Nat) by rfl]
    omega
  have hr : 2^r = n*2 := Nat.pow_succ 2 (N+5)
  have room : 31 * 2 ^ r + 2 ^ r ≤ 2 ^ n := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide)
      (show r+5 ≤ n by unfold r; omega)
    rw [Nat.pow_add,show 2^5 = (32:Nat) by rfl] at h
    omega
  let pad := List.replicate (31 * 2 ^ r) false
  have hb (x : List Bool) (hx : x.length = 2 ^ r) :
      (scan n (pad ++ x)).length ≤ n+2 := by
    have h := bound n (pad ++ x) (by
      unfold pad
      rw [List.length_append, List.length_replicate, hx]
      exact room)
    rw [Nat.pow_one] at h
    exact h
  obtain ⟨x,y,hx,hy,hne,eq⟩ :=
    ShortTables.collide (2 ^ r) (n+2) (fun x => scan n (pad ++ x)) hb (by omega)
  refine ⟨n,r,by omega,by unfold r; omega,x,y,hx,hy,hne,?_,eq⟩
  exact realize n r (by omega) hr
    (fun a => (x[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false)

end GateCode

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1.H1 := by
  intro init step _ _
  exact GateCode.streaming (fun (n : Nat) (t : List Bool) =>
    t.foldl (fun s b => step (s, b)) (init (List.replicate n false)))
