import OMAStatements.S_oeis_a371440

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a371440
noncomputable section

private def N (m : ℕ) := (iter m).length
private def L (m : ℕ) := shortest (iter m)

private lemma spec (m : ℕ) : 1 ≤ L m ∧ L m ≤ N m ∧ UniquePrefix (iter m) (L m) := by
  have w : 1 ≤ N m := by
    unfold N
    induction m with
    | zero => decide
    | succ m ih => rw [iter,List.length_append];omega
  have mem : N m ∈ {k : ℕ | 1 ≤ k ∧ k ≤ (iter m).length ∧ UniquePrefix (iter m) k} :=
    ⟨w,le_rfl,fun i hi h => by unfold N at *;omega⟩
  exact Nat.sInf_mem ⟨_,mem⟩

private lemma more (m : ℕ) : N (m+1)=N m+L m := by
  have h := (spec m).2.1
  simp only [N,L,iter,List.length_append,List.length_take,Nat.min_eq_left
    (show shortest (iter m) ≤ (iter m).length from h)]

private lemma largeN (m : ℕ) : m+2 ≤ N m := by
  induction m with
  | zero => decide
  | succ m ih => rw [more];have := (spec m).1;omega

-- Work in the common infinite extension of the iterates.
private def digit (i : ℕ) := (iter i)[i]?
private def Same (i k : ℕ) := ∀ j < k, digit (i+j)=digit j

private lemma atF {m i : ℕ} (h : i < N m) : digit i = (iter m)[i]? := by
  have st (a b : ℕ) (u : i < N a) (e : a ≤ b) : (iter b)[i]? = (iter a)[i]? := by
    induction b, e using Nat.le_induction with
    | base => rfl
    | succ b _ ih =>
      have t : i < N b := by
        have mono := strictMono_nat_of_lt_succ (f:=N) fun n => by
          rw [more];have := (spec n).1;omega
        exact lt_of_lt_of_le u (mono.monotone (by omega))
      rw [iter,List.getElem?_append_left t,ih]
  have a := largeN i
  exact (st i (i+m) (by omega) (by omega)).symm.trans (st m _ h (by omega))

private lemma copyAt {m i k : ℕ} (h : i+k ≤ N m) :
    ( (iter m).drop i).take k = (iter m).take k ↔ Same i k := by
  constructor
  · intro e j hj
    have t := congrArg (fun w : List ℕ => w[j]?) e
    rw [atF (m:=m) (by omega),atF (m:=m) (by omega)]
    simpa [List.getElem?_take,hj] using t
  intro e
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take,List.getElem?_drop]
  split
  · rw [← atF (m:=m) (by omega),← atF (m:=m) (by omega),e j (by omega)]
  rfl

private lemma copied (m : ℕ) : Same (N m) (L m) := by
  rw [← copyAt (m:=m+1) (more m).ge]
  have h : shortest (iter m) ≤ (iter m).length := (spec m).2.1
  simp [N,L,iter,List.take_append_of_le_length h,Nat.min_eq_left h]

private lemma uniqueAt {i m : ℕ} (a : 0 < i) (e : Same i (L m)) : N m < i + L m :=
  lt_of_not_ge fun h => (spec m).2.2 i a h ((copyAt h).2 e)

private lemma witnessAt {k m : ℕ} (u : 0 < k) (h : k < L m) :
    ∃ i, 0 < i ∧ i+k ≤ N m ∧ Same i k := by
  by_contra! hn
  apply h.not_ge
  have b := (spec m).2.1
  exact Nat.sInf_le ⟨u, show k ≤ N m by omega,fun i a e t => hn i a e ((copyAt (m:=m) e).1 t)⟩

private lemma Same.shorter {i k r : ℕ} (e : Same i k) (h : r ≤ k) : Same i r :=
  fun j hj => e j (by omega)

private lemma larger (m : ℕ) : L m < L (m+1) := by
  by_contra! h
  have e := uniqueAt (i:=N m) (by have := largeN m;omega) ((copied m).shorter h)
  rw [more] at e
  omega

private lemma initial : digit 0=some 0 ∧ digit 1=some 1 := by
  rw [atF (i:=1) (m:=0) (by decide)]
  exact ⟨rfl,rfl⟩

private lemma nextDigit (i : ℕ) (a : digit i=some 1) : digit (i+1)=some 0 := by
  suffices ∀ m j, j+1 < N m → digit j=some 1 → digit (j+1)=some 0 from
    this i i (largeN i) a
  intro m
  induction m with
  | zero =>
    intro j h b
    have : N 0 = 2 := rfl
    rw [show j=0 by omega,initial.1] at b
    contradiction
  | succ m ih =>
    intro j h b
    rw [more] at h
    obtain ⟨p,u,_⟩ := spec m
    by_cases le : j+1 < N m
    · exact ih j le b
    by_cases e : j+1=N m
    · rw [e,← Nat.add_zero (N m),copied m 0 p,initial.1]
    obtain ⟨k,rfl⟩ : ∃ k,j=N m+k := ⟨j-N m,by omega⟩
    rw [copied m k (by omega)] at b
    rw [Nat.add_assoc,copied m (k+1) (by omega)]
    exact ih k (by omega) b

-- The initial lengths are small enough to verify directly.
private def len0 (m : ℕ) := [1,2,3,4,7,8,9,13][m]?.getD 0
private def word0 : ℕ → List ℕ
  | 0 => [0,1]
  | m+1 => word0 m ++ (word0 m).take (len0 m)

private lemma smallL (m : ℕ) (hm : m ≤ 7) : iter m=word0 m ∧ L m=len0 m := by
  have table : ∀ j : Fin 8, let w := word0 j; let k := len0 j
      1 ≤ k ∧ k ≤ w.length ∧
      (∀ i : Fin w.length, 0 < i.val → i.val+k ≤ w.length → (w.drop i.val).take k ≠ w.take k) ∧
      (1 < k → ∃ i : Fin w.length, 0 < i.val ∧ i.val+(k-1) ≤ w.length ∧
        (w.drop i.val).take (k-1) = w.take (k-1)) := by decide +kernel
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have e : iter m=word0 m := by
      cases m with
      | zero => rfl
      | succ n =>
        obtain ⟨a,b⟩ := ih n (by omega) (by omega)
        unfold L at b
        rw [iter,b,a,word0]
    refine ⟨e,?_⟩
    obtain ⟨pos,bnd,u,v⟩ := table ⟨m,by omega⟩
    dsimp only at pos bnd u v
    rw [← e] at bnd u v
    apply le_antisymm
    · exact Nat.sInf_le ⟨pos,bnd,fun i a h => u ⟨i,by omega⟩ a h⟩
    by_contra! t
    obtain ⟨p,_,w⟩ := spec m
    obtain ⟨i,a,b,c⟩ := v (by omega)
    apply w i a (by omega)
    have d := congrArg (List.take (L m)) c
    simpa only [List.take_take,Nat.min_eq_left (show L m ≤ len0 m-1 by omega)] using d

-- Up to length L m, squares of long enough prefixes are impossible.
-- Any earlier match of length L m crosses the join after L m - 1 letters.
private def WordInv (m : ℕ) :=
  13 ≤ L m ∧ 2*L m+1 ≤ N m ∧
  (∀ r b, 0 < r → r < L m → r ≤ b → 13 ≤ r+b → ¬Same r b) ∧
  ∀ i, 0 < i → i < N m → Same i (L m) → i+L m=N m+1 ∧ 3*L m-2 ≤ N m

private lemma start : WordInv 7 := by
  obtain ⟨e,t⟩ := smallL 7 le_rfl
  have u : N 7=36 := by rw [N,e];rfl
  have l : L 7=13 := t
  have w : iter 8=word0 8 := by
    change shortest (iter 7)=13 at l
    rw [show 8=7+1 by rfl,iter,l,e];rfl
  have d (j : ℕ) (a : j < 49) : digit j=(word0 8)[j]? := by
    rw [atF (m:=8) (by rw [N,w];exact a),w]
  have v : ∀ r : Fin 36, 0 < r.val →
      ∃ j : Fin 13, (r.val < 13 → j.val < max r.val (13-r.val)) ∧
      (word0 8)[r.val+j.val]? ≠ (word0 8)[j.val]? := by decide +kernel
  refine ⟨l.ge,by omega,?_,?_⟩
  · intro r b a h s t' c
    obtain ⟨j,k,g⟩ := v ⟨r,by omega⟩ a
    dsimp only at k
    have y := k (by omega)
    apply g
    simp only
    rw [← d _ (by omega),← d _ (by omega),c j (by omega)]
  intro i a h c
  obtain ⟨j,_,g⟩ := v ⟨i,by omega⟩ a
  exfalso
  apply g
  simp only
  rw [← d _ (by omega),← d _ (by omega),c j (by omega)]

private lemma shifted {i k j r b : ℕ} (x : Same i k) (y : Same j b)
    (e : i+r=j) (h : r+b ≤ k) : Same r b := by
  intro u a
  rw [← y u a,← e,Nat.add_assoc,x _ (by omega)]

set_option maxHeartbeats 700000 in
private lemma advance (m : ℕ) (v : WordInv m) : WordInv (m+1) := by
  obtain ⟨g,d,s,w⟩ := v
  have l := larger m
  have n := more m
  have u : L (m+1) ≤ 2*L m-2 := by
    by_contra! b
    obtain ⟨i,a,t,c⟩ := witnessAt (by omega) b
    obtain ⟨e,_⟩ := w i a (by omega) (c.shorter (by omega))
    apply s (L m-1) (L m-1) (by omega) (by omega) le_rfl (by omega)
    exact shifted c ((copied m).shorter (by omega)) (by omega) (by omega)
  have jump (b : L m+1 < L (m+1)) : 3*L m-2 ≤ N m ∧ digit (L m)=some 1 := by
    obtain ⟨i,a,t,c⟩ := witnessAt (by omega) b
    obtain ⟨e,p⟩ := w i a (by omega) (c.shorter (by omega))
    exact ⟨p,by rw [← c (L m) (by omega),e,copied m 1 (by omega),initial.2]⟩
  have b : L (m+1) = L m+1 ∨ 3*L m-2 ≤ N m := by
    by_cases h : L m+1 < L (m+1)
    · exact .inr (jump h).1
    exact .inl (by omega)
  refine ⟨by omega,by omega,?_,?_⟩
  · intro r j a h z t c
    by_cases p : r < L m
    · exact s r j a p z t c
    have := uniqueAt (m:=m) a (c.shorter (by omega))
    omega
  intro i a h c
  have k := uniqueAt a c
  by_cases t : N m < i
  · exfalso
    let r := N (m+1)-i
    have hr : i+r=N (m+1) := by unfold r;omega
    by_cases z : r ≤ L (m+1)-r
    · apply s r (L (m+1)-r) (by omega) (by omega) z (by omega)
      exact shifted c ((copied (m+1)).shorter (by omega)) hr (by omega)
    apply s (L m-r) r (by omega) (by omega) (by omega) (by omega)
    exact shifted (copied m) (c.shorter (by omega)) (by omega) (by omega)
  by_cases t' : i < N m
  · have := (w i a t' (c.shorter l.le)).1
    omega
  by_cases y : L m+1 < L (m+1)
  · have e := c (L m) l
    rw [show i+L m=N (m+1) by omega,← Nat.add_zero (N (m+1)),copied (m+1) 0
      (by omega),initial.1,(jump y).2] at e
    contradiction
  constructor <;> omega

private lemma allInv (m : ℕ) (h : 7 ≤ m) : WordInv m := by
  induction m,h using Nat.le_induction with
  | base => exact start
  | succ k _ ih => exact advance k ih

theorem OMA.solution : type_of% @OMA.S_oeis_a371440.main := by
  intro m
  by_cases hm : m < 7
  · let f (i : ℕ) := (word0 i).take (len0 i)
    have v : ∀ i : Fin 7, (f i).getLast?=some 1 → f (i.val+1)=f i ++ [0] := by
      unfold f
      decide +kernel
    have e (i : ℕ) (h : i ≤ 7) : pre i=f i := by
      obtain ⟨a,b⟩ := smallL i h
      unfold L at b
      rw [pre,b,a]
    rw [e m (by omega),e (m+1) (by omega)]
    exact v ⟨m,hm⟩
  intro a
  obtain ⟨p,u,_⟩ := spec m
  have h : digit (L m-1)=some 1 := by
    rw [atF (m:=m) (by omega)]
    change ((iter m).take (L m)).getLast?=some 1 at a
    simpa only [List.getLast?_eq_getElem?,List.length_take,
      Nat.min_eq_left (show L m ≤ (iter m).length from u),
      List.getElem?_take,if_pos (show L m-1 < L m by omega)] using a
  have l := larger m
  have e : L (m+1)=L m+1 := by
    by_contra! b
    obtain ⟨i,q,t,c⟩ := witnessAt (k:=L m+1) (m:=m+1) (by omega) (by omega)
    rw [more] at t
    have w := ((allInv m (by omega)).2.2.2 i q (by omega) (c.shorter (by omega))).1
    rw [← c (L m-1) (by omega),show i+(L m-1)=N m+0 by omega,copied m 0 p,
      initial.1] at h
    contradiction
  have y := nextDigit _ h
  rw [Nat.sub_add_cancel p,atF (m:=m+1) (by rw [more];omega)] at y
  change (iter (m+1)).take (L (m+1))=(iter m).take (L m) ++ [0]
  rw [e,List.take_add_one,y,iter,List.take_append_of_le_length u]
  rfl
end
