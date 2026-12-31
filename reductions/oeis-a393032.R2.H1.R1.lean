import OMAReductions.R_oeis_a393032_R2

-- Reduction of oeis-a393032.R2.H1
-- Credit: @Cube-Oakley
-- Source: https://oeis.org/A393032
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/74d1a4ce3c20ae5159275afe32093af8bc461cf1/reductions/oeis-a393032.R2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/354830
-- Ordered rows after @sturdy4days, residue windows after @bjquinn.
-- All prefixes here exclude base one.

namespace OMA.R_oeis_a393032_R2_H1_R1
open OMA.S_oeis_a393032

/- At one dyadic scale, count distinct prefix values. Their multiplicities
do not enter the estimate. -/
def H1 : Prop :=
  ∀ k : ℕ, 73 ≤ k →
    let X := 2^k
    ∃ A : Finset ℕ, X/8 + 2 ≤ A.card ∧
      ∀ s ∈ A, X/4 ≤ s ∧ s < X/2 ∧ ∃ L : List (ℕ × ℕ),
        (∀ p ∈ L, 2 ≤ p.1 ∧ 6 ≤ p.2) ∧
        L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
        (L.map (fun p => p.1^p.2)).sum = s

/- Allow exceptions throughout a single interval covering all the
residuals on this scale. The sixth power condition separates the bases. -/
def H2 : Prop :=
  ∀ k : ℕ, 73 ≤ k →
    let X := 2^k
    ∃ E : Finset ℕ, E.card ≤ X/8 ∧
      ∀ t : ℕ, X/2 ≤ t → t < 2*X → t ∉ E →
        ∃ w x y z : ℕ, 2 ≤ w ∧ X < w^6 ∧ w < x ∧ x < y ∧ y < z ∧
          t = w^5 + x^4 + y^3 + z^2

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
private theorem residues (top first levels cap : ℕ)
    (ht : 3 ≤ top) (hf : 1 < first) (hl : 0 < levels) :
  let init := (1 : ℕ)
  let op := fun (b e x : ℕ) =>
    let d := b^e % 16777216
    if b^e ≤ cap then ((x <<< d) &&& ((1 <<< 16777216)-1)) ||| (x >>> (16777216-d)) else 0
  let go (b : ℕ) (xs : List ℕ) :=
    xs.foldr (fun v next (e prev cur : ℕ) =>
      let z := cur ||| op b e prev
      (if z = 0 then v else v ||| z) :: next (e+1) v z) (fun _ _ _ => []) first init 0
  let build := Nat.rec (motive := fun _ => List ℕ) (List.replicate levels init)
    (fun k prev => go (top-k) prev)
  (build (top-2)).getLastD init = (1 <<< 16777216)-1 →
  ∀ n : ℕ, ∃ (a : ℕ) (L : List (ℕ × ℕ)), a ≤ levels * cap ∧
    a % 16777216 = n % 16777216 ∧
    (∀ p ∈ L, 3 ≤ p.1 ∧ p.1 ≤ top ∧ first ≤ p.2 ∧ p.2 < first+levels) ∧
    L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧ (L.map (fun p => p.1^p.2)).sum = a := by
  intro init op go build hall n
  let P (b e m : ℕ) := m < 16777216 ∧ ∃ L : List (ℕ × ℕ),
    (∀ p ∈ L, b ≤ p.1 ∧ p.1 ≤ top ∧ first ≤ p.2 ∧ p.2 ≤ e) ∧
    L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
    (L.map (fun p => p.1^p.2)).sum % 16777216 = m ∧
    (L.map (fun p => p.1^p.2)).sum ≤ (e+1-first)*cap
  have zero (b e i : ℕ) (h : init.testBit i = true) : P b e i := by
    change Nat.testBit (2^0) i = true at h
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
    subst i
    exact ⟨by decide,[],by simp⟩
  have mono {b e b' e' i : ℕ} (h : P b e i) (hb : b' ≤ b) (he : e ≤ e') : P b' e' i := by
    obtain ⟨hi,L,hw,hp,hs,hc⟩ := h
    refine ⟨hi,L,?_,hp,hs,hc.trans (Nat.mul_le_mul_right _ (by omega))⟩
    intro p hh
    obtain ⟨h1,h2,h3,h4⟩ := hw p hh
    exact ⟨hb.trans h1,h2,h3,h4.trans he⟩
  have put (b e x : ℕ) (_hb : 3 ≤ b) (hu : b ≤ top) (he : first ≤ e)
      (h : ∀ i, Nat.testBit x i = true → P (b+1) (e-1) i)
      (m : ℕ) (hm : (op b e x).testBit m = true) : P b e m := by
    let d := b^e % 16777216
    have hd : d < 16777216 := Nat.mod_lt _ (by decide)
    change Nat.testBit (if b^e ≤ cap then
      ((x <<< d) &&& ((1 <<< 16777216)-1)) ||| (x >>> (16777216-d)) else 0) m = true at hm
    split at hm
    case isFalse => simp at hm
    case isTrue hv =>
      have pick : ∃ i, x.testBit i = true ∧ (d+i) % 16777216 = m := by
        rw [Nat.testBit_or,Bool.or_eq_true] at hm
        rcases hm with hm|hm
        · rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
            decide_eq_true_eq, maskBit] at hm
          exact ⟨_,hm.1.2,by rw [Nat.add_sub_of_le hm.1.1,Nat.mod_eq_of_lt hm.2]⟩
        · rw [Nat.testBit_shiftRight] at hm
          have hi := (h _ hm).1
          exact ⟨_,hm,by omega⟩
      obtain ⟨i,hi,eq⟩ := pick
      obtain ⟨_,L,hw,hp,hs,hc⟩ := h i hi
      refine ⟨eq ▸ Nat.mod_lt _ (by decide : 0 < 16777216),(b,e)::L,?_,?_,?_,?_⟩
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
  have mark : ((build (top+1-3)).getLastD init).testBit (n%16777216) = true := by
    rw [show top+1-3 = top-2 by omega,hall,maskBit]
    exact Nat.mod_lt _ (by decide)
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
private theorem span_of_tables (top first levels cap start limit base bits span cmin lo stop : ℕ)
    (ht : 3 ≤ top) (hf : 4 < first) (hl : 0 < levels)
    (hjoin : top < 8*start) (horder : first + levels ≤ 24 + base)
    (hs : start ≤ limit) (hc : 8*limit < 256*cmin)
    (hlo :
      let init := (1 : ℕ)
      let op := fun (b e x : ℕ) =>
        let d := b^e % 16777216
        if b^e ≤ cap then ((x <<< d) &&& ((1 <<< 16777216)-1)) ||| (x >>> (16777216-d)) else 0
      let go (b : ℕ) (xs : List ℕ) :=
        xs.foldr (fun v next (e prev cur : ℕ) =>
          let z := cur ||| op b e prev
          (if z = 0 then v else v ||| z) :: next (e+1) v z) (fun _ _ _ => []) first init 0
      let build := Nat.rec (motive := fun _ => List ℕ) (List.replicate levels init)
        (fun k prev => go (top-k) prev)
      (build (top-2)).getLastD init = (1 <<< 16777216)-1)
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
    ∀ n : ℕ, ∃ a : ℕ, a ≤ levels*cap ∧ a % 16777216 = n % 16777216 ∧
      ∀ r : ℕ, lo ≤ r → r < stop^3 →
        ∃ T : List (ℕ × ℕ), (∀ p ∈ T, 2 ≤ p.1 ∧ p.1 < 256*stop ∧ 3 ≤ p.2) ∧
          T.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
          (T.map (fun p => p.1^p.2)).sum = a + 16777216*r := by
  intro n
  obtain ⟨a,L,ha,ha',hw,hp,hsum⟩ :=
    residues top first levels cap ht (by omega) hl hlo n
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


/- In the quotient choose the largest square leaving at least lo and the
next smaller square. Their distinct bases distinguish the two lists. -/
set_option maxHeartbeats 1400000 in
private theorem two_squares {low high cost lo stop bound : ℕ}
    (floor : cost + 16777216 * (lo + (stop+1)^2) ≤ low)
    (ceiling : high ≤ 16777216 * bound^2)
    (width : lo + 4*bound + 1 ≤ stop^3)
    (band : ∀ n : ℕ, ∃ a : ℕ, a ≤ cost ∧ a % 16777216 = n % 16777216 ∧
      ∀ r : ℕ, lo ≤ r → r < stop^3 →
        ∃ T : List (ℕ × ℕ), (∀ p ∈ T, 2 ≤ p.1 ∧ p.1 < 256*stop ∧ 3 ≤ p.2) ∧
          T.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
          (T.map (fun p => p.1^p.2)).sum = a + 16777216*r)
    (n : ℕ) (hl : low ≤ n) (hh : n ≤ high) :
    ∃ f : Fin 2 → List (ℕ × ℕ), Function.Injective f ∧
      ∀ i, Rep n (f i) ∧ ∀ p ∈ f i, 2 ≤ p.1 := by
  obtain ⟨a,ha,ha',cover⟩ := band n
  let m := (n-a)/16777216
  have eq : n = a + 16777216*m := by unfold m; omega
  have lb : lo + (stop+1)^2 ≤ m := by omega
  let q := Nat.sqrt (m-lo)
  have ql : stop+1 ≤ q := Nat.le_sqrt.mpr (by rw [←pow_two]; omega)
  have sq : q^2 ≤ m-lo := Nat.sqrt_le' _
  have qu : q ≤ bound := by
    have ht : m-lo ≤ bound*bound := by rw [←pow_two]; omega
    exact (Nat.sqrt_le_sqrt ht).trans_eq (Nat.sqrt_eq _)
  have nx : m-lo < (q+1)^2 := Nat.lt_succ_sqrt' _
  have hx (i : Fin 2) :
      ∃ T : List (ℕ × ℕ), Rep n (T++[(4096*(q-i.val),2)]) ∧
        ∀ p ∈ T++[(4096*(q-i.val),2)], 2 ≤ p.1 := by
    let v := q-i.val
    have hv : stop ≤ v ∧ v ≤ q ∧ q ≤ v+1 := by unfold v; omega
    have hv' : v^2 ≤ q^2 := Nat.pow_le_pow_left hv.2.1 _
    have diff : (q+1)^2 ≤ v^2 + 4*q + 1 := by
      have := Nat.pow_le_pow_left hv.2.2 2
      nlinarith
    have hr : lo ≤ m-v^2 := by omega
    have hr' : m-v^2 < stop^3 := by omega
    obtain ⟨T,hw,hp,hs⟩ := cover _ hr hr'
    refine ⟨T,raw (by simp) ?_ ?_ ?_⟩
    · refine List.pairwise_append.mpr ⟨hp,by simp,?_⟩
      intro p h t ht
      obtain rfl := List.mem_singleton.mp ht
      change p.1 < 4096*v ∧ 2 < p.2
      have := hw p h
      omega
    · intro p h
      rcases List.mem_append.mp h with h|h
      · have := hw p h
        omega
      · obtain rfl := List.mem_singleton.mp h
        change 2 ≤ 4096*v ∧ 2 ≤ 2
        have : 0 < v := by
          by_contra! he
          have : stop = 0 := by omega
          rw [this] at width
          norm_num at width
        omega
    · simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,add_zero,hs]
      change a + 16777216*(m-v^2) + (4096*v)^2 = n
      rw [mul_pow,show (4096:ℕ)^2 = 16777216 by decide]
      omega
  choose T ht using hx
  refine ⟨fun i => T i ++ [(4096*(q-i.val),2)],?_,ht⟩
  intro i j h
  have e := List.append_inj_right' h rfl
  simp only [List.cons.injEq,Prod.mk.injEq] at e
  exact Fin.ext (by omega)


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem finite_pairs (n : ℕ) (hn : 2416544459829233 ≤ n) (h : n ≤ 12500000000000000000000) :
    ∃ f : Fin 2 → List (ℕ × ℕ), Function.Injective f ∧
      ∀ i, Rep n (f i) ∧ ∀ p ∈ f i, 2 ≤ p.1 := by
  by_cases h0 : n ≤ 50000000000000000
  · refine two_squares (low := 2416544459829233) (high := 50000000000000000) (cost := 16*2^47)
      (lo := 8491000) (stop := 206) (bound := 55000)
      (by decide) (by decide) (by decide) ?_ n hn h0
    apply span_of_tables 42 8 16 (2^47) 6 500 0 24 15000000 16 8491000 206 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · as_aux_lemma => decide +kernel
    · apply cubes
      · decide
      · decide
      · as_aux_lemma => decide +kernel
  by_cases h1 : n ≤ 100000000000000000000
  · refine two_squares (low := 50000000000000000) (high := 100000000000000000000) (cost := 17*2^51)
      (lo := 1668500) (stop := 250) (bound := 2500000)
      (by decide) (by decide) (by decide) ?_ n (by omega) h1
    apply span_of_tables 39 9 17 (2^51) 5 464 2 22 12000000 15 1668500 250 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · as_aux_lemma => decide +kernel
    · apply cubes
      · decide
      · decide
      · as_aux_lemma => decide +kernel
  refine two_squares (low := 100000000000000000000) (high := 12500000000000000000000) (cost := 20*2^62)
    (lo := 295100) (stop := 480) (bound := 27400000)
    (by decide) (by decide) (by decide) ?_ n (by omega) h
  apply span_of_tables 23 10 20 (2^62) 3 560 6 19 25000000 18 295100 480 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · as_aux_lemma => decide +kernel
  · apply join_cubes 320 190 (by decide) (by decide)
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

/- Reflection s ↦ n-s is injective on the prefix values under consideration.
At most X/8 of them lead to exceptional residuals. Filtering the final
expression by degree recovers the prefix and certifies distinctness. -/
set_option maxHeartbeats 1700000 in
private theorem late_pairs (hA : H1) (hE : H2) (n : ℕ) (hn : 2^73 ≤ n) :
    ∃ f : Fin 2 → List (ℕ × ℕ), Function.Injective f ∧
      ∀ i, Rep n (f i) ∧ ∀ p ∈ f i, 2 ≤ p.1 := by
  let k := Nat.log 2 n
  let X := 2^k
  have hk : 73 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have h1 : X ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2*X := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ'] at this
    exact this
  obtain ⟨A,ha,ha'⟩ := hA k hk
  obtain ⟨E,he,he'⟩ := hE k hk
  change X/8+2 ≤ A.card at ha
  change E.card ≤ X/8 at he
  let bad := fun s => n-s ∈ E
  have count : (A.filter bad).card ≤ E.card := by
    apply Finset.card_le_card_of_injOn (fun s => n-s)
    · intro s hs
      exact (Finset.mem_filter.mp hs).2
    · intro s hs t ht eq
      have hs' : s < X/2 := (ha' s (Finset.mem_filter.mp hs).1).2.1
      have ht' : t < X/2 := (ha' t (Finset.mem_filter.mp ht).1).2.1
      change n-s = n-t at eq
      omega
  let C := A.filter (fun s => ¬bad s)
  have enough : 1 < C.card := by
    have : (A.filter bad).card + C.card = A.card := Finset.card_filter_add_card_filter_not _
    omega
  obtain ⟨s,t,hs,ht,hst⟩ := Finset.one_lt_card_iff.mp enough
  let tag := fun p : ℕ × ℕ => decide (6 ≤ p.2)
  have witness (a : ℕ) (haC : a ∈ C) :
      ∃ T, (Rep n T ∧ ∀ p ∈ T, 2 ≤ p.1) ∧
        ((T.filter tag).map (fun p => p.1^p.2)).sum = a := by
    obtain ⟨haA,haE⟩ := Finset.mem_filter.mp haC
    obtain ⟨_,hau,L,hw,hp,hv⟩ := ha' a haA
    change a < X/2 at hau
    obtain ⟨w,x,y,z,hw2,hw6,hx,hy,hz,eq⟩ :=
      he' (n-a) (by change X/2 ≤ n-a; omega) (by change n-a < 2*X; omega) haE
    change X < w^6 at hw6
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
  obtain ⟨S,hS,eqS⟩ := witness s hs
  obtain ⟨T,hT,eqT⟩ := witness t ht
  have ne : S ≠ T := by
    rintro rfl
    exact hst (eqS.symm.trans eqT)
  refine ⟨fun i => if i.val = 0 then S else T,?_,?_⟩
  · intro i j hij
    dsimp only at hij
    split at hij <;> split at hij <;> first | omega | contradiction | exact (ne hij.symm).elim
  · intro i
    dsimp only
    split <;> assumption


theorem main : H1 → H2 → OMA.R_oeis_a393032_R2.H1 := by
  intro hA hE n hn _ m hm
  by_cases h : m ≤ 12500000000000000000000
  · exact finite_pairs m (by omega) h
  · exact late_pairs hA hE m (by omega)

end
end OMA.R_oeis_a393032_R2_H1_R1
