import OMAReductions.R_oeis_a393031_R1_H2_R1

-- Reduction of oeis-a393031.R1.H2.R1.H2
-- Credit: @Cube-Oakley
-- Source: https://oeis.org/A393031
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/74d1a4ce3c20ae5159275afe32093af8bc461cf1/reductions/oeis-a393031.R1.H2.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/354830
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405345
-- Ordered rows after @sturdy4days and residue windows after @bjquinn.

namespace OMA.R_oeis_a393031_R1_H2_R1_H2_R1
open OMA.S_oeis_a393031

/- Distinct prefix sums in the lower half of one dyadic scale.
The empty prefix may contribute zero. -/
def H1 : Prop :=
  ∀ k : ℕ, 76 ≤ k →
    let X := 2^k
    ∃ A : Finset ℕ, X/8+5 ≤ A.card ∧
      ∀ s ∈ A, s < X/2 ∧ ∃ L : List (ℕ × ℕ),
        (∀ p ∈ L, 2 ≤ p.1 ∧ 6 ≤ p.2) ∧
        L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
        (L.map (fun p => p.1^p.2)).sum = s

/- Only simultaneous exceptions at adjacent residuals count.
The threshold on w separates the four bases from the prefix. -/
def H2 : Prop :=
  ∀ k : ℕ, 76 ≤ k →
    let X := 2^k
    ∃ E : Finset ℕ, E.card ≤ X/8 ∧
      ∀ t : ℕ, X/2 ≤ t → t < 2*X → t ∉ E →
        ∃ u : ℕ, (u = t ∨ u = t-1) ∧
          ∃ w x y z : ℕ, 2 ≤ w ∧ X/2 ≤ w^6 ∧ w < x ∧ x < y ∧ y < z ∧
            u = w^5 + x^4 + y^3 + z^2

section

/- Each row processes one base, using only the preceding row and strictly
smaller exponents for insertion. The same proof works for cyclic rotations
in the residue calculation and truncated shifts in the quotient. -/
set_option maxHeartbeats 1200000 in
private theorem table (start top first levels init : ℕ)
    (op : ℕ → ℕ → ℕ → ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hs : start ≤ top+1)
    (initial : ∀ b e n, init.testBit n = true → P b e n)
    (mono : ∀ {b e b' e' n}, P b e n → b' ≤ b → e ≤ e' → P b' e' n)
    (insert : ∀ b e x, start ≤ b → b ≤ top → first ≤ e →
      (∀ n, Nat.testBit x n = true → P (b+1) (e-1) n) →
      ∀ n, (op b e x).testBit n = true → P b e n) :
  let go (b : ℕ) (xs : List ℕ) :=
    xs.foldr (fun v next (e prev cur : ℕ) =>
      let z := cur ||| op b e prev
      (if z = 0 then v else v ||| z) :: next (e+1) v z) (fun _ _ _ => []) first init 0
  let build := Nat.rec (motive := fun _ => List ℕ) (List.replicate levels init)
    (fun k prev => go (top-k) prev)
  ∀ n, ((build (top+1-start)).getLastD init).testBit n = true →
    P start (first+levels-1) n := by
  intro go build
  let Sound (b e x : ℕ) := ∀ n, x.testBit n = true → P b e n
  let Row (b e : ℕ) (xs : List ℕ) :=
    xs.foldr (fun v tail i => Sound b i v ∧ tail (i+1)) (fun _ => True) e
  have length (b : ℕ) (xs : List ℕ) : (go b xs).length = xs.length := by
    have aux (ys : List ℕ) (f p c : ℕ) :
        (ys.foldr (fun v next (e prev cur : ℕ) =>
          let z := cur ||| op b e prev
          (if z = 0 then v else v ||| z) :: next (e+1) v z) (fun _ _ _ => []) f p c).length =
          ys.length := by
      induction ys generalizing f p c with
      | nil => rfl
      | cons v vs ih => simp only [List.foldr_cons,List.length_cons,ih]
    exact aux xs first init 0
  have changeRow (b : ℕ) (hb : start ≤ b) (hu : b ≤ top) (xs : List ℕ)
      (hx : Row (b+1) first xs) : Row b first (go b xs) := by
    let loop (ys : List ℕ) := ys.foldr (fun v next (e prev cur : ℕ) =>
      let z := cur ||| op b e prev
      (if z = 0 then v else v ||| z) :: next (e+1) v z) (fun _ _ _ => [])
    have aux (ys : List ℕ) (e prev cur : ℕ) (he : first ≤ e)
        (hp : Sound (b+1) (e-1) prev) (hc : Sound b (e-1) cur)
        (hy : Row (b+1) e ys) : Row b e (loop ys e prev cur) := by
      induction ys generalizing e prev cur with
      | nil => trivial
      | cons x xs ih =>
        change Sound (b+1) e x ∧ Row (b+1) (e+1) xs at hy
        let z := cur ||| op b e prev
        have hz : Sound b e z := by
          intro n hn
          unfold z at hn
          rw [Nat.testBit_or, Bool.or_eq_true] at hn
          exact hn.elim (fun h => mono (hc n h) le_rfl (by omega)) (insert b e prev hb hu he hp n)
        change Sound b e (if z = 0 then x else x ||| z) ∧ Row b (e+1) (loop xs (e+1) x z)
        refine ⟨?_,ih (e+1) x z (by omega) (by simpa using hy.1) (by simpa using hz) hy.2⟩
        intro n hn
        have old : x.testBit n = true → P b e n := fun h => mono (hy.1 n h) (by omega) le_rfl
        split at hn
        · exact old hn
        · rw [Nat.testBit_or,Bool.or_eq_true] at hn
          exact hn.elim old (hz n)
    exact aux xs first init 0 le_rfl (initial _ _) (by intro n h; simp at h) hx
  have rows (j : ℕ) (hj : j ≤ top+1-start) :
      Row (top+1-j) first (build j) ∧ (build j).length = levels := by
    induction j with
    | zero =>
      have ini (e k b : ℕ) : Row b e (List.replicate k init) := by
        induction k generalizing e with
        | zero => trivial
        | succ k ih => exact ⟨initial _ _, ih (e+1)⟩
      exact ⟨ini first levels _, List.length_replicate⟩
    | succ j ih =>
      obtain ⟨hx,hn⟩ := ih (by omega)
      rw [show top+1-(j+1) = top-j by omega]
      change Row (top-j) first (go (top-j) (build j)) ∧ (go (top-j) (build j)).length = _
      refine ⟨changeRow (top-j) (by omega) (by omega) _ ?_,(length _ _).trans hn⟩
      rwa [show top-j+1 = top+1-j by omega]
  have last (e : ℕ) (xs : List ℕ) (h : Row start e xs) :
      Sound start (e+xs.length-1) (xs.getLastD init) := by
    induction xs generalizing e with
    | nil => exact initial _ _
    | cons x xs ih =>
      change Sound start e x ∧ Row start (e+1) xs at h
      cases xs with
      | nil => simpa using h.1
      | cons y ys =>
        have := ih (e+1) h.2
        rw [show e+(x::y::ys).length-1 = e+1+(y::ys).length-1 by simp; omega]
        exact this
  obtain ⟨hx, hn⟩ := rows (top+1-start) le_rfl
  rw [show top+1-(top+1-start) = start by omega] at hx
  have hh := last _ _ hx
  rwa [hn] at hh

private theorem maskBit (u k : ℕ) :
    Nat.testBit ((1 <<< u)-1) k = true ↔ k < u := by
  rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

/- Keep both a bound on the true sum and its exact residue. A shifted bit
beyond the left edge returns at the right edge in this calculation. -/
set_option maxHeartbeats 1500000 in
private theorem residues (D top first levels cap : ℕ)
    (hD : 0 < D) (ht : 3 ≤ top) (hf : 1 < first) (hl : 0 < levels) :
  let init := (1 : ℕ)
  let op := fun (b e x : ℕ) =>
    let d := b^e % D
    if b^e ≤ cap then ((x <<< d) &&& ((1 <<< D)-1)) ||| (x >>> (D-d)) else 0
  let go (b : ℕ) (xs : List ℕ) :=
    xs.foldr (fun v next (e prev cur : ℕ) =>
      let z := cur ||| op b e prev
      (if z = 0 then v else v ||| z) :: next (e+1) v z) (fun _ _ _ => []) first init 0
  let build := Nat.rec (motive := fun _ => List ℕ) (List.replicate levels init)
    (fun k prev => go (top-k) prev)
  (build (top-2)).getLastD init = (1 <<< D)-1 →
  ∀ n : ℕ, ∃ (a : ℕ) (L : List (ℕ × ℕ)), a ≤ levels * cap ∧
    a % D = n % D ∧
    (∀ p ∈ L, 3 ≤ p.1 ∧ p.1 ≤ top ∧ first ≤ p.2 ∧ p.2 < first+levels) ∧
    L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧ (L.map (fun p => p.1^p.2)).sum = a := by
  intro init op go build hall n
  let P (b e m : ℕ) := m < D ∧ ∃ L : List (ℕ × ℕ),
    (∀ p ∈ L, b ≤ p.1 ∧ p.1 ≤ top ∧ first ≤ p.2 ∧ p.2 ≤ e) ∧
    L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
    (L.map (fun p => p.1^p.2)).sum % D = m ∧
    (L.map (fun p => p.1^p.2)).sum ≤ (e+1-first)*cap
  have zero (b e i : ℕ) (h : init.testBit i = true) : P b e i := by
    change Nat.testBit (2^0) i = true at h
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
    subst i
    exact ⟨hD,[],by simp⟩
  have mono {b e b' e' i : ℕ} (h : P b e i) (hb : b' ≤ b) (he : e ≤ e') : P b' e' i := by
    obtain ⟨hi,L,hw,hp,hs,hc⟩ := h
    refine ⟨hi,L,?_,hp,hs,hc.trans (Nat.mul_le_mul_right _ (by omega))⟩
    intro p hh
    obtain ⟨h1,h2,h3,h4⟩ := hw p hh
    exact ⟨hb.trans h1,h2,h3,h4.trans he⟩
  have put (b e x : ℕ) (_hb : 3 ≤ b) (hu : b ≤ top) (he : first ≤ e)
      (h : ∀ i, Nat.testBit x i = true → P (b+1) (e-1) i)
      (m : ℕ) (hm : (op b e x).testBit m = true) : P b e m := by
    let d := b^e % D
    have hd : d < D := Nat.mod_lt _ hD
    change Nat.testBit (if b^e ≤ cap then
      ((x <<< d) &&& ((1 <<< D)-1)) ||| (x >>> (D-d)) else 0) m = true at hm
    split at hm
    case isFalse => simp at hm
    case isTrue hv =>
      have pick : ∃ i, x.testBit i = true ∧ (d+i) % D = m := by
        rw [Nat.testBit_or,Bool.or_eq_true] at hm
        rcases hm with hm|hm
        · rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
            decide_eq_true_eq, maskBit] at hm
          exact ⟨_,hm.1.2,by rw [Nat.add_sub_of_le hm.1.1,Nat.mod_eq_of_lt hm.2]⟩
        · rw [Nat.testBit_shiftRight] at hm
          have hi := (h _ hm).1
          refine ⟨_,hm,?_⟩
          rw [show d+(D-d+m) = m+D by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨i,hi,eq⟩ := pick
      obtain ⟨_,L,hw,hp,hs,hc⟩ := h i hi
      refine ⟨eq ▸ Nat.mod_lt _ hD,(b,e)::L,?_,?_,?_,?_⟩
      · intro p hk
        rcases List.mem_cons.mp hk with rfl|hk
        · exact ⟨le_rfl,hu,he,le_rfl⟩
        · obtain ⟨h1,h2,h3,h4⟩ := hw p hk
          exact ⟨by omega,h2,h3,by omega⟩
      · refine List.pairwise_cons.mpr ⟨?_,hp⟩
        intro p hk
        obtain ⟨h1,_,_,h4⟩ := hw p hk
        exact ⟨h1,by change p.2 < e; omega⟩
      · simp only [List.map_cons,List.sum_cons]
        rw [Nat.add_mod,hs]
        exact eq
      · simp only [List.map_cons,List.sum_cons]
        rw [show e+1-first = (e-1+1-first)+1 by omega, Nat.succ_mul]
        omega
  have mark : ((build (top+1-3)).getLastD init).testBit (n%D) = true := by
    rw [show top+1-3 = top-2 by omega,hall,maskBit]
    exact Nat.mod_lt _ hD
  obtain ⟨_,L,hw,hp,hs,hc⟩ := table 3 top first levels init op P (by omega) zero mono put _ mark
  rw [show first+levels-1+1-first = levels by omega] at hc
  refine ⟨_,L,hc,hs,?_,hp,rfl⟩
  intro p hk
  obtain ⟨h1,h2,h3,h4⟩ := hw p hk
  exact ⟨h1,h2,h3,by omega⟩


/- Work in units of 2^24. The initial choices are zero and a single
power at base two with exponent above every exponent of the low list. -/
set_option maxHeartbeats 1300000 in
private theorem seed (start top levels base bits cap : ℕ) (hs : start ≤ top) :
  let first := (4 : ℕ)
  let init := Nat.rec (motive := fun _ => ℕ) 1
    (fun j y => y ||| (1 <<< (2^(base+j)))) bits
  let op := fun (b e x : ℕ) =>
    let v := (8*b)^e
    if v < 16777216*cap ∧ v % 16777216 = 0 then
      (x <<< (v/16777216)) &&& ((1 <<< cap)-1) else 0
  let go (b : ℕ) (xs : List ℕ) :=
    xs.foldr (fun v next (e prev cur : ℕ) =>
      let z := cur ||| op b e prev
      (if z = 0 then v else v ||| z) :: next (e+1) v z) (fun _ _ _ => []) first init 0
  let build := Nat.rec (motive := fun _ => List ℕ) (List.replicate levels init)
    (fun k prev => go (top-k) prev)
  ∀ n, ((build (top+1-start)).getLastD init).testBit n = true →
    ∃ (M : List (ℕ × ℕ)) (u : ℕ), (u = 0 ∨ ∃ j, 24+base ≤ j ∧ u = 2^j) ∧
      (∀ p ∈ M, 8*start ≤ p.1 ∧ p.1 ≤ 8*top ∧ 4 ≤ p.2 ∧ p.2 < 4+levels) ∧
      M.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (M.map (fun p => p.1^p.2)).sum + u = 16777216*n := by
  intro first init op go build
  let P (b e n : ℕ) := ∃ (M : List (ℕ × ℕ)) (u : ℕ),
    (u = 0 ∨ ∃ j, 24+base ≤ j ∧ u = 2^j) ∧
    (∀ p ∈ M, 8*b ≤ p.1 ∧ p.1 ≤ 8*top ∧ 4 ≤ p.2 ∧ p.2 ≤ e) ∧
    M.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
    (M.map (fun p => p.1^p.2)).sum + u = 16777216*n
  have initial (b e n : ℕ) (h : init.testBit n = true) : P b e n := by
    let tags := Nat.rec (motive := fun _ => ℕ) 1
      (fun j y => y ||| (1 <<< (2^(base+j))))
    have aux (k : ℕ) (hk : (tags k).testBit n = true) :
        n = 0 ∨ ∃ j, n = 2^(base+j) := by
      induction k with
      | zero =>
        change Nat.testBit (2^0) n = true at hk
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at hk
        exact Or.inl (by omega)
      | succ j ih =>
        change (tags j ||| (1 <<< (2^(base+j)))).testBit n = true at hk
        rw [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
          decide_eq_true_eq] at hk
        exact hk.elim ih (fun e => Or.inr ⟨j,by omega⟩)
    refine ⟨[],16777216*n,?_,by simp,by simp,by simp⟩
    rcases aux bits h with rfl|⟨j,rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨24+(base+j),by omega,by rw [pow_add 2 24]; rfl⟩
  have mono {b e b' e' i : ℕ} (h : P b e i) (hb : b' ≤ b) (he : e ≤ e') : P b' e' i := by
    obtain ⟨M,u,hv,hw,hp,hsum⟩ := h
    refine ⟨M,u,hv,?_,hp,hsum⟩
    intro p hh
    obtain ⟨h1,h2,h3,h4⟩ := hw p hh
    exact ⟨by omega,h2,h3,h4.trans he⟩
  have put (b e x : ℕ) (_hb : start ≤ b) (hu : b ≤ top) (he : 4 ≤ e)
      (h : ∀ i, Nat.testBit x i = true → P (b+1) (e-1) i)
      (m : ℕ) (hm : (op b e x).testBit m = true) : P b e m := by
    let v := (8*b)^e
    change Nat.testBit (if v < 16777216*cap ∧ v % 16777216 = 0 then
      (x <<< (v/16777216)) &&& ((1 <<< cap)-1) else 0) m = true at hm
    split at hm
    case isFalse => simp at hm
    case isTrue hv =>
      rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
        decide_eq_true_eq] at hm
      obtain ⟨M,u,hv',hw,hp,hsum⟩ := h _ hm.1.2
      refine ⟨(8*b,e)::M,u,hv',?_,?_,?_⟩
      · intro p hk
        rcases List.mem_cons.mp hk with rfl|hk
        · exact ⟨le_rfl,Nat.mul_le_mul_left _ hu,he,le_rfl⟩
        · obtain ⟨h1,h2,h3,h4⟩ := hw p hk
          exact ⟨by omega,h2,h3,by omega⟩
      · refine List.pairwise_cons.mpr ⟨?_,hp⟩
        intro p hk
        obtain ⟨h1,_,_,h4⟩ := hw p hk
        exact ⟨by change 8*b < p.1; omega,by change p.2 < e; omega⟩
      · change v + (M.map (fun p => p.1^p.2)).sum + u = 16777216*m
        omega
  intro n hn
  obtain ⟨M,u,hu,hw,hp,hsum⟩ :=
    table start top 4 levels init op P (by omega) initial mono put _ hn
  refine ⟨M,u,hu,?_,hp,hsum⟩
  intro p hk
  obtain ⟨h1,h2,h3,h4⟩ := hw p hk
  exact ⟨h1,h2,h3,by omega⟩


/- At cube j retain bits for the sums still at or to its right. After
checking up to the next cube, drop the completed segment and start that
next translate. Each translate has its own cube witness. -/
set_option maxHeartbeats 1500000 in
private theorem cubes (s first lo stop : ℕ)
    (hs : first ≤ stop) (hl : first^3 ≤ lo) :
  let scan := Nat.rec (motive := fun _ => ℕ × Bool) (s,true)
    (fun i q =>
      let j := first+i
      let len := (j+1)^3-j^3
      let left := lo-j^3
      ((q.1 >>> len) ||| s, q.2 &&
        decide (((q.1 &&& ((1 <<< len)-1)) >>> left) = (1 <<< (len-left))-1)))
  (scan (stop-first)).2 = true →
  ∀ m : ℕ, lo ≤ m → m < stop^3 →
    ∃ c r : ℕ, first ≤ c ∧ c < stop ∧ s.testBit r = true ∧ c^3+r = m := by
  intro scan ok m hm hm'
  let Good (b n : ℕ) := ∃ c r : ℕ, first ≤ c ∧ c ≤ b ∧ s.testBit r = true ∧ c^3+r = n
  have window (x len left : ℕ)
      (h : ((x &&& ((1 <<< len)-1)) >>> left) = (1 <<< (len-left))-1)
      (r : ℕ) (hr : left ≤ r) (hr' : r < len) : x.testBit r = true := by
    have hbit := (maskBit (len-left) (r-left)).mpr (by omega)
    rw [←h,Nat.testBit_shiftRight,Nat.testBit_and,Bool.and_eq_true] at hbit
    rw [Nat.add_sub_of_le hr] at hbit
    exact hbit.1
  have spec (i : ℕ) (hok : (scan i).2 = true) :
      (∀ n, lo ≤ n → n < (first+i)^3 →
        ∃ c r : ℕ, first ≤ c ∧ c < first+i ∧ s.testBit r = true ∧ c^3+r = n) ∧
      ∀ r, (scan i).1.testBit r = true → Good (first+i) ((first+i)^3+r) := by
    induction i with
    | zero =>
      refine ⟨?_,fun r h => ⟨first,r,le_rfl,le_rfl,h,rfl⟩⟩
      intro n h h'
      simp only [Nat.add_zero] at h'
      omega
    | succ i ih =>
      let j := first+i
      let len := (j+1)^3-j^3
      let left := lo-j^3
      have hpow : j^3 ≤ (j+1)^3 := Nat.pow_le_pow_left (by omega) _
      change ((scan i).2 &&
        decide ((((scan i).1 &&& ((1 <<< len)-1)) >>> left) = (1 <<< (len-left))-1)) = true at hok
      rw [Bool.and_eq_true,decide_eq_true_eq] at hok
      obtain ⟨past,live⟩ := ih hok.1
      rw [show first+(i+1) = j+1 by unfold j; omega]
      constructor
      · intro n hn hn'
        by_cases hx : n < j^3
        · obtain ⟨c,r,hc,hc',hr,eq⟩ := past n hn hx
          exact ⟨c,r,hc,by unfold j; omega,hr,eq⟩
        have hb := window _ _ _ hok.2 (n-j^3) (by unfold left; omega) (by unfold len; omega)
        obtain ⟨c,r,hc,hc',hr,eq⟩ := live _ hb
        change c^3+r = j^3+(n-j^3) at eq
        exact ⟨c,r,hc,by unfold j; omega,hr,by omega⟩
      · intro r hr
        change (((scan i).1 >>> len) ||| s).testBit r = true at hr
        rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at hr
        rcases hr with h|h
        · obtain ⟨c,t,hc,hc',ht,eq⟩ := live _ h
          change c^3+t = j^3+_ at eq
          exact ⟨c,t,hc,by unfold j; omega,ht,by unfold len at eq; omega⟩
        · exact ⟨j+1,r,by unfold j; omega,le_rfl,h,rfl⟩
  have h := (spec (stop-first) ok).1
  rw [Nat.add_sub_of_le hs] at h
  exact h m hm hm'


private theorem join_cubes {s first lo stop : ℕ} (mid later : ℕ)
    (hl : first ≤ later) (hu : mid ≤ stop)
    (a : ∀ m : ℕ, lo ≤ m → m < mid^3 →
      ∃ c r : ℕ, first ≤ c ∧ c < mid ∧ s.testBit r = true ∧ c^3+r = m)
    (b : ∀ m : ℕ, mid^3 ≤ m → m < stop^3 →
      ∃ c r : ℕ, later ≤ c ∧ c < stop ∧ s.testBit r = true ∧ c^3+r = m) :
    ∀ m : ℕ, lo ≤ m → m < stop^3 →
      ∃ c r : ℕ, first ≤ c ∧ c < stop ∧ s.testBit r = true ∧ c^3+r = m := by
  intro m hm hm'
  by_cases h : m < mid^3
  · obtain ⟨c,r,hc,hc',hr,eq⟩ := a m hm h
    exact ⟨c,r,hc,hc'.trans_le hu,hr,eq⟩
  · obtain ⟨c,r,hc,hc',hr,eq⟩ := b m (le_of_not_gt h) hm'
    exact ⟨c,r,hl.trans hc,hc',hr,eq⟩

/- The two tables meet at the strict cut between the last low base and
the first high base. The optional power of two goes in front. -/
set_option maxHeartbeats 2000000 in
private theorem span_of_tables (D top first levels cap start limit base bits span cmin lo stop : ℕ)
    (hD : 0 < D) (ht : 3 ≤ top) (hf : 4 < first) (hl : 0 < levels)
    (hjoin : top < 8*start) (horder : first + levels ≤ 24 + base)
    (hs : start ≤ limit) (hc : 8*limit < 256*cmin)
    (hlo :
      let init := (1 : ℕ)
      let op := fun (b e x : ℕ) =>
        let d := b^e % D
        if b^e ≤ cap then ((x <<< d) &&& ((1 <<< D)-1)) ||| (x >>> (D-d)) else 0
      let go (b : ℕ) (xs : List ℕ) :=
        xs.foldr (fun v next (e prev cur : ℕ) =>
          let z := cur ||| op b e prev
          (if z = 0 then v else v ||| z) :: next (e+1) v z) (fun _ _ _ => []) first init 0
      let build := Nat.rec (motive := fun _ => List ℕ) (List.replicate levels init)
        (fun k prev => go (top-k) prev)
      (build (top-2)).getLastD init = (1 <<< D)-1)
    (hhi :
      let top := limit
      let levels := first-4
      let cap := span
      let first := (4 : ℕ)
      let init := Nat.rec (motive := fun _ => ℕ) 1
        (fun j y => y ||| (1 <<< (2^(base+j)))) bits
      let op := fun (b e x : ℕ) =>
        let v := (8*b)^e
        if v < 16777216*cap ∧ v % 16777216 = 0 then
          (x <<< (v/16777216)) &&& ((1 <<< cap)-1) else 0
      let go (b : ℕ) (xs : List ℕ) :=
        xs.foldr (fun v next (e prev cur : ℕ) =>
          let z := cur ||| op b e prev
          (if z = 0 then v else v ||| z) :: next (e+1) v z) (fun _ _ _ => []) first init 0
      let build := Nat.rec (motive := fun _ => List ℕ) (List.replicate levels init)
        (fun k prev => go (top-k) prev)
      let s := (build (top+1-start)).getLastD init
      ∀ m : ℕ, lo ≤ m → m < stop^3 →
        ∃ c r : ℕ, cmin ≤ c ∧ c < stop ∧ s.testBit r = true ∧ c^3+r = m) :
    ∀ n : ℕ, ∃ a : ℕ, a ≤ levels*cap ∧ a % D = n % D ∧
      ∀ r : ℕ, lo ≤ r → r < stop^3 →
        ∃ T : List (ℕ × ℕ), (∀ p ∈ T, 2 ≤ p.1 ∧ p.1 < 256*stop ∧ 3 ≤ p.2) ∧
          T.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
          (T.map (fun p => p.1^p.2)).sum = a + 16777216*r := by
  intro n
  obtain ⟨a,L,ha,ha',hw,hp,hsum⟩ :=
    residues D top first levels cap hD ht (by omega) hl hlo n
  refine ⟨a,ha,ha',?_⟩
  intro r hr hr'
  obtain ⟨c,m,hc1,hc2,hm,eq⟩ := hhi r hr hr'
  obtain ⟨M,u,hu,hmw,hmp,hms⟩ := seed start limit (first-4) base bits span hs m hm
  have early : ∃ A : List (ℕ × ℕ), (∀ p ∈ A, 2 ≤ p.1 ∧ p.1 ≤ top ∧ first ≤ p.2) ∧
      A.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
      (A.map (fun p => p.1^p.2)).sum = a+u := by
    rcases hu with rfl|⟨j,hj,rfl⟩
    · refine ⟨L,?_,hp,by simpa using hsum⟩
      intro p h
      obtain ⟨h1,h2,h3,_⟩ := hw p h
      exact ⟨by omega,h2,h3⟩
    · refine ⟨(2,j)::L,?_,?_,?_⟩
      · intro p h
        rcases List.mem_cons.mp h with rfl|h
        · exact ⟨le_rfl,by change 2 ≤ top; omega,by change first ≤ j; omega⟩
        · obtain ⟨h1,h2,h3,_⟩ := hw p h
          exact ⟨by omega,h2,h3⟩
      · refine List.pairwise_cons.mpr ⟨?_,hp⟩
        intro p h
        obtain ⟨h1,_,_,h4⟩ := hw p h
        exact ⟨h1,by change p.2 < j; omega⟩
      · simp only [List.map_cons,List.sum_cons,hsum,add_comm]
  obtain ⟨A,hwA,hpA,hsA⟩ := early
  have spec (p : ℕ × ℕ) (hh : p ∈ A++M) :
      2 ≤ p.1 ∧ p.1 < 256*c ∧ 4 ≤ p.2 := by
    rcases List.mem_append.mp hh with hh|hh
    · obtain ⟨h1,h2,h3⟩ := hwA p hh
      omega
    · obtain ⟨h1,h2,h3,_⟩ := hmw p hh
      omega
  have hp' : (A++M).Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) := by
    refine List.pairwise_append.mpr ⟨hpA,hmp,?_⟩
    intro p h q h'
    obtain ⟨_,h2,h3⟩ := hwA p h
    obtain ⟨k1,_,_,k4⟩ := hmw q h'
    omega
  refine ⟨(A++M)++[(256*c,3)],?_,?_,?_⟩
  · intro p h
    rcases List.mem_append.mp h with h|h
    · have := spec p h
      omega
    · obtain rfl := List.mem_singleton.mp h
      change 2 ≤ 256*c ∧ 256*c < 256*stop ∧ 3 ≤ 3
      omega
  · refine List.pairwise_append.mpr ⟨hp',by simp,?_⟩
    intro p h q h'
    obtain rfl := List.mem_singleton.mp h'
    have := spec p h
    exact ⟨this.2.1,this.2.2⟩
  · simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,hsA]
    rw [mul_pow,show (256:ℕ)^3 = 16777216 by decide]
    omega


/- A nonempty ordered list avoiding 1 satisfies both normalization clauses. -/
private theorem raw {n : ℕ} {T : List (ℕ × ℕ)}
    (hne : T ≠ []) (hp : T.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2))
    (hw : ∀ p ∈ T, 2 ≤ p.1 ∧ 2 ≤ p.2)
    (hs : (T.map (fun p => p.1^p.2)).sum = n) :
    Rep n T ∧ ∀ p ∈ T, 2 ≤ p.1 := by
  refine ⟨⟨hne,hp,?_,hs,?_,?_⟩,fun p h => (hw p h).1⟩
  · intro p h
    have := hw p h
    omega
  · rintro x rfl
    have := (hw (1,x) (by simp)).1
    contradiction
  · rintro x q M rfl
    have := (hw (1,x) (by simp)).1
    contradiction


/- The odd numbers congruent to 1 modulo 8 are exactly the odd
square classes modulo 4096. Choose one root modulo 2048. Scaling by
64 leaves just 15 bits to be prescribed by the prefix table. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem first_lift (r : ℕ) (h : r % 32768 = 4096) :
    ∃ z : ℕ, z < 131072 ∧ ∀ j : ℕ, (131072*j+z)^2 % 16777216 = r % 16777216 := by
  let f : Fin 512 → Fin 512 := fun i =>
    ⟨(i.val*(2*i.val+1))%512,Nat.mod_lt _ (by decide)⟩
  have ordered (x y : ℕ) (hy : y < 512) (hxy : x ≤ y)
      (he : (x*(2*x+1))%512 = (y*(2*y+1))%512) : x = y := by
    have hmul : x*(2*x+1) ≤ y*(2*y+1) := Nat.mul_le_mul hxy (by omega)
    have div : 512 ∣ y*(2*y+1)-x*(2*x+1) := (Nat.modEq_iff_dvd' hmul).mp he
    have eq : y*(2*y+1)-x*(2*x+1) = (y-x)*(2*(x+y)+1) := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hxy
      rw [Nat.add_sub_cancel_left, Nat.sub_eq_iff_eq_add hmul]
      ring
    rw [eq] at div
    have cp : Nat.Coprime 512 (2*(x+y)+1) :=
      (Nat.coprime_two_left.mpr ⟨x+y,rfl⟩).pow_left 9
    have e := cp.dvd_of_dvd_mul_right div
    have : y-x = 0 := Nat.eq_zero_of_dvd_of_lt e (by omega)
    omega
  have inj : Function.Injective f := by
    intro i j hij
    have he := congrArg Fin.val hij
    apply Fin.ext
    rcases le_total i.val j.val with h|h
    · exact ordered _ _ j.isLt h he
    · exact (ordered _ _ i.isLt h he.symm).symm
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective inj ⟨r%16777216/32768,by omega⟩
  have ht' := congrArg Fin.val ht
  change t.val*(2*t.val+1)%512 = r%16777216/32768 at ht'
  have sq : (4*t.val+1)^2 = 8*(t.val*(2*t.val+1))+1 := by ring
  refine ⟨64*(4*t.val+1),by omega,?_⟩
  intro j
  have eq : (131072*j+64*(4*t.val+1))^2 =
      16777216*(1024*j*j+j*(4*t.val+1))+4096*(4*t.val+1)^2 := by ring
  rw [eq,sq]
  omega

/- Length bound for a translated interval. A square base within gap-1
of the largest usable base leaves a remainder in the quotient table. -/
set_option maxHeartbeats 1600000 in
private theorem append_square {n a lo stop bound gap v : ℕ}
    (hs : 0 < stop) (ha : a+16777216*lo ≤ n)
    (ceiling : n < bound^2)
    (width : 16777216*lo + 2*gap*bound ≤ 16777216*stop^3)
    (cover : ∀ r : ℕ, lo ≤ r → r < stop^3 →
      ∃ T : List (ℕ × ℕ), (∀ p ∈ T, 2 ≤ p.1 ∧ p.1 < 256*stop ∧ 3 ≤ p.2) ∧
        T.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
        (T.map (fun p => p.1^p.2)).sum = a + 16777216*r)
    (cong : v^2 % 16777216 = (n-a) % 16777216)
    (hv : 256*stop ≤ v ∧ v ≤ Nat.sqrt (n-a-16777216*lo) ∧
      Nat.sqrt (n-a-16777216*lo)+1 ≤ v+gap) :
    ∃ T : List (ℕ × ℕ), Rep n (T++[(v,2)]) ∧
      ∀ p ∈ T++[(v,2)], 2 ≤ p.1 := by
  let m := n-a-16777216*lo
  let q := Nat.sqrt m
  change 256*stop ≤ v ∧ v ≤ q ∧ q+1 ≤ v+gap at hv
  have sq : q^2 ≤ m := Nat.sqrt_le' _
  have qu : q < bound := Nat.sqrt_lt.mpr (by rw [←pow_two]; unfold m; omega)
  have nx : m < (q+1)^2 := Nat.lt_succ_sqrt' _
  have hv' : v^2 ≤ q^2 := Nat.pow_le_pow_left hv.2.1 _
  have diff : (q+1)^2 ≤ v^2 + 2*gap*bound := by
    have h1 : q+1-v ≤ gap := by omega
    have h2 : q+1+v ≤ 2*bound := by omega
    have h3 := Nat.mul_le_mul h1 h2
    rw [Nat.sub_mul] at h3
    have h5 := (Nat.sub_le_iff_le_add).mp h3
    nlinarith only [h5]
  let r := (n-a-v^2)/16777216
  have eq : n = a + 16777216*r + v^2 := by
    unfold m at sq
    unfold r
    omega
  unfold m at nx sq
  have hr : lo ≤ r := by omega
  have hr' : r < stop^3 := by omega
  obtain ⟨T,hw,hp,ht⟩ := cover r hr hr'
  refine ⟨T,raw (by simp) ?_ ?_ ?_⟩
  · refine List.pairwise_append.mpr ⟨hp,by simp,?_⟩
    intro p h t ht'
    obtain rfl := List.mem_singleton.mp ht'
    change p.1 < v ∧ 2 < p.2
    have := hw p h
    omega
  · intro p h
    rcases List.mem_append.mp h with h|h
    · have := hw p h
      omega
    · obtain rfl := List.mem_singleton.mp h
      change 2 ≤ v ∧ 2 ≤ 2
      omega
  · simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,ht]
    exact eq.symm

/- At the bottom of the range all three bases use a single lifted root.
Consecutive choices are spaced by 131072. -/
set_option maxHeartbeats 1400000 in
private theorem first_three {low high cost lo stop bound : ℕ}
    (hs : 0 < stop) (hmin : 4096 ≤ low)
    (floor : cost + 16777216*lo + (393216+256*stop)^2 ≤ low)
    (ceiling : high < bound^2)
    (width : 16777216*lo + 2*393216*bound ≤ 16777216*stop^3)
    (band : ∀ n : ℕ, ∃ a : ℕ, a ≤ cost ∧ a % 32768 = n % 32768 ∧
      ∀ r : ℕ, lo ≤ r → r < stop^3 →
        ∃ T : List (ℕ × ℕ), (∀ p ∈ T, 2 ≤ p.1 ∧ p.1 < 256*stop ∧ 3 ≤ p.2) ∧
          T.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
          (T.map (fun p => p.1^p.2)).sum = a + 16777216*r)
    (n : ℕ) (hl : low ≤ n) (hh : n ≤ high) :
    ∃ f : Fin 3 → List (ℕ × ℕ), Function.Injective f ∧
      ∀ i, Rep n (f i) ∧ ∀ p ∈ f i, 2 ≤ p.1 := by
  obtain ⟨a,ha,ha',cover⟩ := band (n-4096)
  obtain ⟨z,hz,cong⟩ := first_lift (n-a) (by omega)
  let q := Nat.sqrt (n-a-16777216*lo)
  have ql : 393216+256*stop ≤ q := Nat.le_sqrt.mpr (by rw [←pow_two]; omega)
  let j := (q-z)/131072
  let v := fun i : Fin 3 => 131072*(j-i.val)+z
  have hx (i : Fin 3) :
      ∃ T : List (ℕ × ℕ), Rep n (T++[(v i,2)]) ∧
        ∀ p ∈ T++[(v i,2)], 2 ≤ p.1 := by
    apply append_square hs (by omega) (hh.trans_lt ceiling) width cover (cong _)
    change 256*stop ≤ v i ∧ v i ≤ q ∧ q+1 ≤ v i+393216
    unfold v j
    omega
  choose T ht using hx
  refine ⟨fun i => T i ++ [(v i,2)],?_,ht⟩
  intro i k h
  have e := List.append_inj_right' h rfl
  simp only [List.cons.injEq,Prod.mk.injEq] at e
  have eq : v i = v k := by omega
  unfold v j at eq
  exact Fin.ext (by omega)

/- The three square classes are distinguished by their remainders.
For the third one, use both 1024 and 7168 modulo 8192. The largest
gap between consecutive permitted bases in any class is 6144. -/
private theorem square_classes (r q : ℕ)
    (hr : r = 0 ∨ r = 4194304 ∨ r = 1048576) (hq : 6144 ≤ q) :
    ∃ v : ℕ, v ≤ q ∧ q+1 ≤ v+6144 ∧ v^2 % 16777216 = r := by
  rcases hr with rfl|rfl|rfl
  · refine ⟨4096*(q/4096),by omega,by omega,?_⟩
    rw [mul_pow,show (4096:ℕ)^2 = 16777216 by decide,Nat.mul_mod_right]
  · let j := (q-2048)/4096
    refine ⟨4096*j+2048,by unfold j; omega,by unfold j; omega,?_⟩
    rw [show (4096*j+2048)^2 = 16777216*(j^2+j)+4194304 by ring]
    omega
  · let j := (q-1024)/8192
    by_cases h : q < 8192*j+7168
    · refine ⟨8192*j+1024,by unfold j; omega,by omega,?_⟩
      rw [show (8192*j+1024)^2 = 16777216*(4*j^2+j)+1048576 by ring]
      omega
    · refine ⟨8192*j+7168,by omega,by unfold j; omega,?_⟩
      rw [show (8192*j+7168)^2 = 16777216*(4*j^2+7*j+3)+1048576 by ring]
      omega

set_option maxHeartbeats 1400000 in
private theorem later_three {low high cost lo stop bound : ℕ}
    (hs : 0 < stop) (hmin : 4194304 ≤ low)
    (floor : cost + 16777216*lo + (6144+256*stop)^2 ≤ low)
    (ceiling : high < bound^2)
    (width : 16777216*lo + 2*6144*bound ≤ 16777216*stop^3)
    (band : ∀ n : ℕ, ∃ a : ℕ, a ≤ cost ∧ a % 16777216 = n % 16777216 ∧
      ∀ r : ℕ, lo ≤ r → r < stop^3 →
        ∃ T : List (ℕ × ℕ), (∀ p ∈ T, 2 ≤ p.1 ∧ p.1 < 256*stop ∧ 3 ≤ p.2) ∧
          T.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
          (T.map (fun p => p.1^p.2)).sum = a + 16777216*r)
    (n : ℕ) (hl : low ≤ n) (hh : n ≤ high) :
    ∃ f : Fin 3 → List (ℕ × ℕ), Function.Injective f ∧
      ∀ i, Rep n (f i) ∧ ∀ p ∈ f i, 2 ≤ p.1 := by
  let R : Fin 3 → ℕ := fun i => if i.val = 0 then 0 else if i.val = 1 then 4194304 else 1048576
  have uniq : Function.Injective R := by
    intro i k h
    unfold R at h
    split_ifs at h <;> omega
  have hx (i : Fin 3) :
      ∃ (v : ℕ) (T : List (ℕ × ℕ)), v^2 % 16777216 = R i ∧
        Rep n (T++[(v,2)]) ∧ ∀ p ∈ T++[(v,2)], 2 ≤ p.1 := by
    have hr : R i = 0 ∨ R i = 4194304 ∨ R i = 1048576 := by
      unfold R
      split_ifs <;> omega
    obtain ⟨a,ha,ha',cover⟩ := band (n-R i)
    let q := Nat.sqrt (n-a-16777216*lo)
    have hq : 6144+256*stop ≤ q := Nat.le_sqrt.mpr (by rw [←pow_two]; omega)
    obtain ⟨v,hv,hv',eq⟩ := square_classes (R i) q hr (by omega)
    have hg : 256*stop ≤ v ∧ v ≤ q ∧ q+1 ≤ v+6144 := by omega
    have he : v^2 % 16777216 = (n-a) % 16777216 := by omega
    obtain ⟨T,hT⟩ := append_square hs (by omega) (hh.trans_lt ceiling) width cover he hg
    exact ⟨v,T,eq,hT⟩
  choose v T ht using hx
  refine ⟨fun i => T i ++ [(v i,2)],?_,fun i => (ht i).2⟩
  intro i k h
  have e := List.append_inj_right' h rfl
  simp only [List.cons.injEq,Prod.mk.injEq] at e
  apply uniq
  rw [←(ht i).1,←(ht k).1,show v i = v k by omega]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem finite_triples (n : ℕ) (hn : 178914650562802 ≤ n) (h : n ≤ 75557863725914323419136) :
    ∃ f : Fin 3 → List (ℕ × ℕ), Function.Injective f ∧
      ∀ i, Rep n (f i) ∧ ∀ p ∈ f i, 2 ≤ p.1 := by
  by_cases h0 : n ≤ 100000000000000000
  · refine first_three (low := 178914650562802) (high := 100000000000000000) (cost := 15*2^42)
      (lo := 497695) (stop := 285) (bound := 320000000)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ n hn h0
    apply span_of_tables 32768 25 9 15 (2^42) 4 464 0 24 12000000 15 497695 285
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · as_aux_lemma => decide +kernel
    · apply cubes <;> as_aux_lemma => decide +kernel
  by_cases h1 : n ≤ 100000000000000000000
  · refine later_three (low := 100000000000000000) (high := 100000000000000000000) (cost := 17*2^51)
      (lo := 1668500) (stop := 250) (bound := 10100000000)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ n (by omega) h1
    apply span_of_tables 16777216 39 9 17 (2^51) 5 464 2 22 12000000 15 1668500 250
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · as_aux_lemma => decide +kernel
    · apply cubes <;> as_aux_lemma => decide +kernel
  by_cases h2 : n ≤ 3500000000000000000000
  · refine later_three (low := 100000000000000000000) (high := 3500000000000000000000) (cost := 20*2^62)
      (lo := 295100) (stop := 362) (bound := 60000000000)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_ n (by omega) h2
    apply span_of_tables 16777216 23 10 20 (2^62) 3 448 6 18 16000000 15 295100 362
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · as_aux_lemma => decide +kernel
    · apply join_cubes 215 120 (by decide) (by decide)
      · apply cubes <;> as_aux_lemma => decide +kernel
      · apply cubes <;> as_aux_lemma => decide +kernel
  refine later_three (low := 3500000000000000000000) (high := 75557863725914323419136) (cost := 19*2^67)
    (lo := 295100) (stop := 587) (bound := 274877906945)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ n (by omega) h
  apply span_of_tables 16777216 23 11 19 (2^67) 3 536 6 19 24380000 17 295100 587
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · as_aux_lemma => decide +kernel
  · apply join_cubes 182 66 (by decide) (by decide)
    · apply cubes <;> as_aux_lemma => decide +kernel
    · apply join_cubes 266 130 (by decide) (by decide)
      · apply cubes <;> as_aux_lemma => decide +kernel
      · apply join_cubes 344 230 (by decide) (by decide)
        · apply cubes <;> as_aux_lemma => decide +kernel
        · apply join_cubes 432 316 (by decide) (by decide)
          · apply cubes <;> as_aux_lemma => decide +kernel
          · apply join_cubes 514 407 (by decide) (by decide)
            · apply cubes <;> as_aux_lemma => decide +kernel
            · apply cubes <;> as_aux_lemma => decide +kernel

private theorem term_bound {p : ℕ × ℕ} (L : List (ℕ × ℕ)) (h : p ∈ L) :
    p.1^p.2 ≤ (L.map (fun a => a.1^a.2)).sum := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|hp
    · omega
    · have := ih hp
      omega

/- At most X/8 distinct prefix values reflect into E. Partition the
survivors by whether their residual is usable at n. Every member of
the second class is usable at n-1. Five survivors force three for a
single argument, recovered by filtering the list by degree. -/
set_option maxHeartbeats 2300000 in
private theorem late_triples (hA : H1) (hE : H2) (n : ℕ) (hn : 2^76 ≤ n) :
    ∃ m : ℕ, (m = n ∨ m = n-1) ∧
      ∃ f : Fin 3 → List (ℕ × ℕ), Function.Injective f ∧
        ∀ i, Rep m (f i) ∧ ∀ p ∈ f i, 2 ≤ p.1 := by
  classical
  let k := Nat.log 2 n
  let X := 2^k
  have hk : 76 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have h1 : X ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2*X := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ'] at this
    exact this
  obtain ⟨A,ha,ha'⟩ := hA k hk
  obtain ⟨E,he,he'⟩ := hE k hk
  change X/8+5 ≤ A.card at ha
  change E.card ≤ X/8 at he
  let bad := fun s => n-s ∈ E
  have count : (A.filter bad).card ≤ E.card := by
    apply Finset.card_le_card_of_injOn (fun s => n-s)
    · intro s hs
      exact (Finset.mem_filter.mp hs).2
    · intro s hs t ht eq
      have hs' : s < X/2 := (ha' s (Finset.mem_filter.mp hs).1).1
      have ht' : t < X/2 := (ha' t (Finset.mem_filter.mp ht).1).1
      change n-s = n-t at eq
      omega
  let C := A.filter (fun s => ¬bad s)
  have enough : 5 ≤ C.card := by
    have : (A.filter bad).card + C.card = A.card := Finset.card_filter_add_card_filter_not _
    omega
  let good := fun m a : ℕ => ∃ w x y z : ℕ, 2 ≤ w ∧ X/2 ≤ w^6 ∧
    w < x ∧ x < y ∧ y < z ∧ m-a = w^5 + x^4 + y^3 + z^2
  have splitOff : ∃ (m : ℕ) (S : Finset ℕ), (m = n ∨ m = n-1) ∧
      3 ≤ S.card ∧ ∀ a ∈ S, a ∈ A ∧ good m a := by
    by_cases large : 3 ≤ (C.filter (good n)).card
    · refine ⟨n,_,Or.inl rfl,large,?_⟩
      intro a h
      obtain ⟨haC,hg⟩ := Finset.mem_filter.mp h
      exact ⟨(Finset.mem_filter.mp haC).1,hg⟩
    · have cnt : (C.filter (good n)).card + (C.filter (fun a => ¬good n a)).card = C.card :=
        Finset.card_filter_add_card_filter_not _
      refine ⟨n-1,C.filter (fun a => ¬good n a),Or.inr rfl,by omega,?_⟩
      intro a h
      obtain ⟨haC,hg⟩ := Finset.mem_filter.mp h
      obtain ⟨haA,haE⟩ := Finset.mem_filter.mp haC
      have hau : a < X/2 := (ha' a haA).1
      obtain ⟨u,hu,hw⟩ := he' (n-a) (by change X/2 ≤ n-a; omega)
        (by change n-a < 2*X; omega) haE
      refine ⟨haA,?_⟩
      rcases hu with rfl | rfl
      · exact (hg hw).elim
      · unfold good
        rw [show n-1-a = n-a-1 by omega]
        exact hw
  obtain ⟨m,S,hm,hS,hs⟩ := splitOff
  let tag := fun p : ℕ × ℕ => decide (6 ≤ p.2)
  have witness (a : ℕ) (haS : a ∈ S) :
      ∃ T, (Rep m T ∧ ∀ p ∈ T, 2 ≤ p.1) ∧
        ((T.filter tag).map (fun p => p.1^p.2)).sum = a := by
    obtain ⟨haA,w,x,y,z,hw2,hw6,hx,hy,hz,eq⟩ := hs a haS
    obtain ⟨hau,L,hw,hp,hv⟩ := ha' a haA
    change a < X/2 at hau
    let M : List (ℕ × ℕ) := [(w,5),(x,4),(y,3),(z,2)]
    have hm : M.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) := by
      simp [M,hx,hy,hz,hx.trans hy,hy.trans hz,(hx.trans hy).trans hz]
    have order : (L++M).Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) := by
      refine List.pairwise_append.mpr ⟨hp,hm,?_⟩
      intro p h q h'
      obtain ⟨hb,hd⟩ := hw p h
      have bound := term_bound L h
      rw [hv] at bound
      have hlt : p.1 < w := by
        by_contra! heq
        have := (Nat.pow_le_pow_left heq 6).trans (Nat.pow_le_pow_right (by omega) hd)
        omega
      simp only [M,List.mem_cons,List.not_mem_nil,or_false] at h'
      rcases h' with rfl|rfl|rfl|rfl <;> simp only <;> omega
    refine ⟨L++M,raw (by simp [M]) order ?_ ?_,?_⟩
    · intro p h
      rcases List.mem_append.mp h with h|h
      · have := hw p h
        omega
      · simp only [M,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl|rfl <;> simp only <;> omega
    · simp only [M,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        List.map_nil,List.sum_nil,add_zero,hv]
      omega
    · have hf : L.filter tag = L :=
        List.filter_eq_self.mpr (fun p h => decide_eq_true (hw p h).2)
      have hM : M.filter tag = [] := by simp [M,tag]
      rw [List.filter_append,hf,hM,List.append_nil,hv]
  let f := fun i : Fin 3 => S.equivFin.symm (Fin.castLE hS i)
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val S.card) (S.equivFin.symm.injective h))
  have pick (i : Fin 3) := witness (f i).val (f i).property
  choose T ht using pick
  refine ⟨m,hm,T,?_,fun i => (ht i).1⟩
  intro i j hij
  apply inj
  apply Subtype.ext
  rw [←(ht i).2,←(ht j).2,hij]

theorem main : H1 → H2 → OMA.R_oeis_a393031_R1_H2_R1.H2 := by
  intro hA hE n hn
  by_cases h : n ≤ 75557863725914323419136
  · exact ⟨n,Or.inl rfl,finite_triples n (by omega) h⟩
  · exact late_triples hA hE n (by omega)

end
end OMA.R_oeis_a393031_R1_H2_R1_H2_R1
