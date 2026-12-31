import OMAReductions.R_oeis_a391251_R1

-- Reduction oeis-a391251.R1.H1.R1 of the square-index step of @samyycX.
-- Credit: @planet-poler-egion, with OpenAI Codex (GPT-6.3 Astra Persistent Standard).
/-!
A signed binary separation k = 2^m q ± r with max(r², 2qr) < 2^m
splits the square into three disjoint pieces. We prove that each pair of
odd ends other than (1,1) leaves at most one gap length for each sign.
The first nonzero coefficient of a polynomial formed from q,r alone
gives that exponent. There is no search over m and no finite cutoff on q,r.

H1 asks whether every non-small odd solution has a separation. H2 and H3
are the two tests at the reconstructed exponents. The exceptional 27 is
represented by 2^5 - 5. The unit pair gives the Mersenne family or the
excluded 2^m + 1. These three hypotheses remain open in this reduction.

Original sequence: https://oeis.org/A391251 (Antti Karttunen).
The polynomial definition is from the statement by Sudharsan Rajendiran.
The concatenation identities proved here are Lemma 2.1 in K. Dilcher
and H. Tomkins, Integers 18 (2018), https://math.colgate.edu/~integers/s29/s29.pdf,
attributed to A. Schinzel (Publ. Math. Debrecen 79 (2011), 83-88).
The unit-pair obstruction also appears in @Qwert-ly's desk note 2956516.
Here it follows by direct evaluation at 3. The two low-term tests are
allowed to move with q and r.
The elementary even and odd recurrences are adapted from @samyycX,
https://github.com/lefttosolve2/open-math-agents/pull/131096.
-/

namespace OMA.R_oeis_a391251_R1_H1_R1

open Polynomial OMA.S_oeis_a391251

/-- Existence of a separation, without classifying the ends. -/
def H1 : Prop := ∀ k : ℕ, 3 < k → Odd k → B (k^2) = B k ^ 2 →
  ∃ q r m : ℕ, Odd q ∧ Odd r ∧ r^2 < 2^m ∧ 2*(q*r) < 2^m ∧
    (k=2^m*q+r ∨ k=2^m*q-r)

/-- The one positive-sign test per pair of odd ends. -/
def H2 : Prop := ∀ q r : ℕ, Odd q → Odd r → ¬ (q=1 ∧ r=1) →
  let l := Nat.log 2 (max (r^2) (2*(q*r)))
  let p : ℕ := if 2^l≤2*(q*r) then 1 else 2
  let A := B (r^2)*(B (q*r) + (1-X)*B ((q*r)+1))*(B (q^2) + (1-X)*B ((q^2)+1))-B r^2*(B (q) + (1-X)*B ((q)+1))^2
  let k := 2^(l+1+(A.natTrailingDegree-p))*q+r
  B (k^2) ≠ B k ^ 2

/-- The one negative-sign test per pair, allowing 27. -/
def H3 : Prop := ∀ q r : ℕ, Odd q → Odd r → ¬ (q=1 ∧ r=1) →
  let l := Nat.log 2 (max (r^2) (2*(q*r)))
  let p : ℕ := if 2^l≤2*(q*r) then 1 else 2
  let A := B (r^2)*(B (q*r) + (1-X)*B ((q*r)-1))*(B (q^2) + (1-X)*B ((q^2)-1))-B r^2*(B (q) + (1-X)*B ((q)-1))^2
  let k := 2^(l+1+(A.natTrailingDegree-p))*q-r
  B (k^2) = B k ^ 2 → k=27

-- The elementary precursor lemmas on B are adapted from @samyycX, R1 (PR 131096).
theorem bEven (n : ℕ) : B (2 * n) = X * B n := by
  cases n with
  | zero => simp [B]
  | succ n =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, B]
    simp only [show (2 * n + 2) % 2 = 0 by omega, if_true,
      show (2 * n + 2) / 2 = n + 1 by omega]

theorem bOdd (n : ℕ) : B (2 * n + 1) = B n + B (n + 1) := by
  cases n with
  | zero => simp [B]
  | succ n =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, B]
    simp only [show ¬ ((2 * n + 1 + 2) % 2 = 0) by omega, if_false,
      show (2 * n + 1 + 2) / 2 = n + 1 by omega]

theorem bConcat (a d b : ℕ) (hb : b ≤ 2^d) :
    B (2^d*a+b) = B (2^d-b)*B a+B b*B (a+1) := by
  induction d generalizing b with
  | zero =>
    rw [pow_zero] at hb
    interval_cases b <;> simp [B]
  | succ d ih =>
    rw [pow_succ'] at hb ⊢
    let c := b/2
    have hc : c ≤ 2^d := by dsimp [c]; omega
    by_cases he : b=2*c
    · rw [he, mul_assoc, show 2*(2^d*a)+2*c=2*(2^d*a+c) by omega,
        show 2*2^d-2*c=2*(2^d-c) by omega, bEven, bEven, bEven, ih c hc]
      ring
    · have ho : b=2*c+1 := by dsimp [c] at *; omega
      have hc' : c+1 ≤ 2^d := by omega
      rw [ho, mul_assoc, show 2*(2^d*a)+(2*c+1)=2*(2^d*a+c)+1 by omega,
        show 2*2^d-(2*c+1)=2*(2^d-(c+1))+1 by omega,
        bOdd,bOdd,bOdd,show 2^d-(c+1)+1=2^d-c by omega, Nat.add_assoc,
        ih c hc, ih (c+1) hc']
      ring

theorem bConcatNeg (a d b : ℕ) (ha : 0<a) (hb : b ≤ 2^d) :
    B (2^d*a-b) = B (2^d-b)*B a + B b*B (a-1) := by
  rw [show 2^d*a-b=2^d*(a-1)+(2^d-b) by
        rw [Nat.mul_sub,Nat.mul_one]
        have hx := Nat.le_mul_of_pos_right (2^d) ha
        omega,
    bConcat (a-1) d (2^d-b) (by omega), Nat.sub_sub_self hb, Nat.sub_add_cancel ha]
  ring

theorem oddAtZero {n : ℕ} (hn : Odd n) : (B n).eval 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨a,rfl⟩ := hn
    by_cases h : a=0
    · simp [h,B]
    rw [bOdd,eval_add]
    rcases Nat.even_or_odd a with ⟨b,hb⟩|hb
    · have h' : Odd (a+1) := ⟨b,by omega⟩
      rw [ih (a+1) (by omega) h',show a=2*b by omega,bEven,eval_mul,eval_X]
      ring
    · obtain ⟨b,hb⟩ := hb
      rw [ih a (by omega) ⟨b,hb⟩,show a+1=2*(b+1) by omega,bEven,eval_mul,eval_X]
      ring

theorem edgeZero {n : ℕ} (hn : Odd n) :
    (B (n) + (1-X)*B ((n)+1)).eval 0 = 1 ∧ (B (n) + (1-X)*B ((n)-1)).eval 0 = 1 := by
  have he := oddAtZero hn
  obtain ⟨a,ha⟩ := hn
  rw [show n+1=2*(a+1) by omega, show n-1=2*a by omega,bEven,bEven]
  simp [he]

theorem evenEdge (n : ℕ) (hn : 0<n) :
    (B (2*n) + (1-X)*B ((2*n)+1))=(B (n) + (1-X)*B ((n)+1)) ∧ (B (2*n) + (1-X)*B ((2*n)-1))=(B (n) + (1-X)*B ((n)-1)) := by
  rw [bEven, bOdd,show 2*n-1=2*(n-1)+1 by omega,bOdd,Nat.sub_add_cancel hn]
  constructor <;> ring

theorem cStep (d b : ℕ) (hb : b ≤ 2^d) : ((X-1)*B (2^(d+1)-(b)) + B (b)) = X*((X-1)*B (2^(d)-(b)) + B (b)) := by
  have h := bConcatNeg 2 d b (by decide) hb
  have hx : B 2=X := by simp [B]
  rw [pow_succ,h,hx,show 2-1=(1:ℕ) by rfl,show B 1=1 by simp [B]]
  ring

theorem cEven (d b : ℕ) : ((X-1)*B (2^(d+1)-(2*b)) + B (2*b))=X*((X-1)*B (2^(d)-(b)) + B (b)) := by
  rw [pow_succ',show 2*2^d-2*b=2*(2^d-b) by omega,bEven,bEven]
  ring

theorem cShift {b d : ℕ} (hb : b ≤ 2^d) (u : ℕ) :
    ((X-1)*B (2^(d+u)-(b)) + B (b)) = X^u*((X-1)*B (2^(d)-(b)) + B (b)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [← Nat.add_assoc,cStep _ _ (le_trans hb
      (Nat.pow_le_pow_right (by decide : 0<2) (show d≤d+u by omega))),ih,pow_succ]
    ring

theorem cHigh (d b : ℕ) (hd : 0<d) (ho : Odd b) (hl : 2^d<b) (hu : b<2^(d+1)) :
    ∃ G : ℤ[X], ((X-1)*B (2^(d+1)-(b)) + B (b))=X*G ∧ G.eval 0=2 := by
  let u := b-2^d
  rw [pow_succ] at hu
  have hu' : u≤2^d := by dsimp [u]; omega
  have hu0 : b=2^d+u := by dsimp [u]; omega
  have he : 2^d%2=0 := by
    rw [show d=d-1+1 by omega,pow_succ]
    omega
  have ho1 : Odd u := by rw [Nat.odd_iff] at ho ⊢; omega
  have ho2 : Odd (2^d-u) := by rw [Nat.odd_iff] at ho ⊢; omega
  have h := bConcat 1 d u hu'
  rw [mul_one,show B 1=1 by simp [B], show B (1+1)=X by simp [B]] at h
  refine ⟨B (2^d-u)+B u,?_,?_⟩
  · rw [hu0,pow_succ,show 2^d*2-(2^d+u)=2^d-u by omega,h]
    ring
  · rw [eval_add,oddAtZero ho2,oddAtZero ho1]
    norm_num

theorem cAny (d b : ℕ) (ho : Odd b) (hu : b<2^(d+1)) :
    ∃ G : ℤ[X], ((X-1)*B (2^(d+1)-(b)) + B (b))=X*G ∧ 0≤G.eval 0 := by
  by_cases he : b≤2^d
  · refine ⟨((X-1)*B (2^(d)-(b)) + B (b)),cStep d b he,?_⟩
    cases d with
    | zero =>
      rw [pow_zero] at he
      obtain ⟨a,ha⟩ := ho
      rw [show b=1 by omega]
      simp [B]
    | succ d =>
      have hh : Odd (2^(d+1)-b) := by
        rw [Nat.odd_iff] at ho ⊢
        rw [pow_succ] at he ⊢
        omega
      rw [eval_add,eval_mul,eval_sub,eval_X,eval_one,oddAtZero ho,oddAtZero hh]
      norm_num
  have hd : 0<d := by
    by_contra! h
    rw [show d=0 by omega] at hu he
    norm_num at hu he
    omega
  obtain ⟨G,h,h'⟩ := cHigh d b hd ho (by omega) hu
  exact ⟨G,h,by omega⟩

/-- The gap-edge term occurs first at 1 or 2 steps. Possible ties add, never cancel. -/
theorem edge_unique_data (d q r y : ℕ) (hq : Odd q) (hr : Odd r)
    (hy : y=2*(q*r)+1 ∨ y=2*(q*r)-1)
    (h1 : r^2<2^(d+3)) (h2 : 2*(q*r)<2^(d+3))
    (h0 : 2^(d+2)≤r^2 ∨ 2^(d+2)≤2*(q*r)) :
    let p : ℕ := if 2^(d+2)≤2*(q*r) then 1 else 2
    ∃ R W Y T : ℤ[X], ((X-1)*B (2^(d+3)-(r)) + B (r))=X^p*X*R ∧ ((X-1)*B (2^(d+3)-(2*(q*r))) + B (2*(q*r)))=X^p*X*W ∧
      ((X-1)*B (2^(d+3)-(y)) + B (y))=X^p*Y ∧ X*((X-1)*B (2^(d+3)-(r^2)) + B (r^2))=X^p*T ∧ 0 < Y.eval 0 + T.eval 0 := by
  have hr2 := hr.pow (n:=2)
  have hqr := hq.mul hr
  have hq' : 0<q := by obtain ⟨a,ha⟩:=hq; omega
  have hr' : 0<r := by obtain ⟨a,ha⟩:=hr; omega
  have hq0 : r ≤ q*r := Nat.le_mul_of_pos_left r hq'
  have hy0 : Odd y := by rw [Nat.odd_iff]; omega
  have hy1 : y < 2^(d+3) := by
    rw [pow_succ] at h2 ⊢
    omega
  have ha : q*r < 2^(d+2) := by rw [pow_succ] at h2; omega
  have hb : r < 2^(d+2) := by omega
  have h4 : 2^(d+2)=4*2^d := by rw [pow_add]; ring
  have hw : 2^(d+2)≠2*(q*r) := by
    rw [Nat.odd_iff] at hqr
    omega
  dsimp only
  by_cases hh : 2^(d+2)≤2*(q*r)
  · rw [if_pos hh]
    have hey : 2^(d+2)<y := by omega
    obtain ⟨Y,hY,hYe⟩ := cHigh (d+2) y (by omega) hy0 hey hy1
    obtain ⟨G,hG,_⟩ := cAny (d+2) (r^2) hr2 h1
    obtain ⟨R,hR,_⟩ := cAny (d+1) r hr hb
    obtain ⟨W,hW,_⟩ := cAny (d+1) (q*r) hqr ha
    refine ⟨R,W,Y,X*G,?_,?_,?_,?_,?_⟩
    · rw [cStep _ _ hb.le,hR]; ring
    · rw [cEven,hW]; ring
    · rw [pow_one,hY]
    · rw [pow_one,hG]
    · simp [hYe]
  · rw [if_neg hh]
    have he : 2^(d+2)<r^2 := by
      rw [Nat.odd_iff] at hr2
      omega
    have hey : y<2^(d+2) := by omega
    have ha' : q*r < 2^(d+1) := by rw [pow_succ] at hh; omega
    have hb' : r < 2^(d+1) := by omega
    obtain ⟨Y,hY,hYe⟩ := cAny (d+1) y hy0 hey
    obtain ⟨G,hG,hGe⟩ := cHigh (d+2) (r^2) (by omega) hr2 he h1
    obtain ⟨R,hR,_⟩ := cAny d r hr hb'
    obtain ⟨W,hW,_⟩ := cAny d (q*r) hqr ha'
    refine ⟨R,W,Y,G,?_,?_,?_,?_,?_⟩
    · rw [cStep _ _ hb.le,cStep _ _ hb'.le,hR]; ring
    · rw [cEven,cStep _ _ ha'.le,hW]; ring
    · rw [cStep _ _ hey.le,hY]; ring
    · rw [hG]; ring
    · omega

theorem low_term {p u : ℕ} {Q U A F S T R W Y V L N P G I J K : ℤ[X]}
    (hv : X*V = X^p*T)
    (hK : (X-1)*K = X^u*(X^p*X*R)*Q - F*L)
    (hI : (X-1)*I = X^u*(X^p*X*W)*U - X*A*N)
    (hJ : (X-1)*J = X^u*(X^p*Y)*U - P*N)
    (hG : (X-1)*G = X^u*V*I-S*(I+(1-X)*J))
    (h0 : G=K^2)
    (hQ : U.eval 0=1) (hA : A.eval 0=1) (hN : N.eval 0=1) (hS : S.eval 0=1)
    (ht : 0 < Y.eval 0 + T.eval 0) :
    ∃ Z : ℤ[X], S*(X*A+(1-X)*P)*N-F^2*L^2 = X^(u+p)*Z ∧ 0<Z.eval 0 := by
  let Z := S*(X*W+(1-X)*Y)*U + T*A*N - X^u*V*X*W*U +
    X^u*X^p*X^2*R^2*Q^2 - 2*X*R*Q*F*L
  have hh : (X-1)*((X-1)*G)=X^u*V*((X-1)*I)-S*((X-1)*I+(1-X)*((X-1)*J)) := by
    rw [hG]
    ring
  have ht' : X^u*X*V*A*N=X^u*X^p*T*A*N := by
    rw [mul_assoc _ X V,hv]
    ring
  rw [hI,hJ] at hh
  refine ⟨Z,?_,?_⟩
  · calc
      _ = S*(X*A+(1-X)*P)*N-F^2*L^2 - (X-1)*((X-1)*G)+((X-1)*K)^2 := by
        rw [h0]
        ring
      _ = X^(u+p)*Z := by
        rw [hK,hh,pow_add]
        dsimp only [Z]
        calc
          _ = X^u*X^p*(S*(X*W+(1-X)*Y)*U + T*A*N - X^u*V*X*W*U +
              X^u*X^p*X^2*R^2*Q^2 - 2*X*R*Q*F*L)
              + (X^u*X*V*A*N-X^u*X^p*T*A*N) := by ring
          _ = _ := by rw [ht']; ring
  · simpa [Z,hQ,hA,hN,hS] using ht

theorem normPlus (d u a b : ℕ) (hb : b≤2^d) :
    (X-1)*B (2^(d+u)*a+b) = X^u*((X-1)*B (2^(d)-(b)) + B (b))*B a-B b*(B (a) + (1-X)*B ((a)+1)) := by
  rw [bConcat a (d+u) b (le_trans hb (Nat.pow_le_pow_right (by decide : 0<2) (by omega))),
    ←cShift hb u]
  ring

theorem normMinus (d u a b : ℕ) (ha : 0<a) (hb : b≤2^d) :
    (X-1)*B (2^(d+u)*a-b) = X^u*((X-1)*B (2^(d)-(b)) + B (b))*B a-B b*(B (a) + (1-X)*B ((a)-1)) := by
  rw [bConcatNeg a (d+u) b ha (le_trans hb (Nat.pow_le_pow_right (by decide : 0<2) (by omega))),
    ←cShift hb u]
  ring

/-- For this sign the first nonzero coefficient determines the gap length. -/
theorem candidatePlus (d q r u : ℕ) (hq : Odd q) (hr : Odd r)
    (h1 : r^2<2^(d+3)) (h2 : 2*(q*r)<2^(d+3))
    (h0 : 2^(d+2)≤r^2 ∨ 2^(d+2)≤2*(q*r))
    (he : B ((2^(d+3+u)*q+r)^2)=B (2^(d+3+u)*q+r)^2) :
    let p : ℕ := if 2^(d+2)≤2*(q*r) then 1 else 2
    ∃ Z : ℤ[X], B (r^2)*(B (q*r) + (1-X)*B ((q*r)+1))*(B (q^2) + (1-X)*B ((q^2)+1))-B r^2*(B (q) + (1-X)*B ((q)+1))^2=X^(u+p)*Z ∧ 0<Z.eval 0 := by
  let p : ℕ := if 2^(d+2)≤2*(q*r) then 1 else 2
  let w := 2*(q*r)
  let a := 2^(d+3+u)*q^2+w
  have hq' : 0<q := by obtain ⟨j,hj⟩:=hq; omega
  have hr' : 0<r := by obtain ⟨j,hj⟩:=hr; omega
  have hqr : 0<q*r := by positivity
  have hq2 : 0<q^2 := by positivity
  have hr0 : r≤2^(d+3) := le_trans (Nat.le_mul_of_pos_left r hq') (by omega)
  have hw0 : w+1 ≤ 2^(d+3) := by dsimp [w]; omega
  obtain ⟨R,W,Y,T,hR,hW,hY,hT,ht⟩ := edge_unique_data d q r (w+1) hq hr
    (Or.inl rfl) h1 h2 h0
  have hk := normPlus (d+3) u q r hr0
  have hi := normPlus (d+3) u (q^2) w h2.le
  have hj := normPlus (d+3) u (q^2) (w+1) hw0
  have hg := normPlus (d+3) u a (r^2) h1.le
  have ha : (2^(d+3+u)*q+r)^2=2^(d+3+u)*a+r^2 := by
    dsimp [a]
    dsimp [w]; ring
  have haw : 2^(d+3+u)*q^2+(w+1)=a+1 := by
    dsimp [a]; omega
  rw [ha] at he
  rw [hR] at hk
  rw [show 2^(d+3+u)*q^2+w=a from rfl,show w=2*(q*r) from rfl,hW,bEven] at hi
  rw [haw,hY] at hj
  have hh := low_term (u:=u) (p:=p) hT hk hi hj hg he
    (oddAtZero (hq.pow (n:=2))) (oddAtZero (hq.mul hr))
    (edgeZero (hq.pow (n:=2))).1 (oddAtZero (hr.pow (n:=2))) ht
  have hed := (evenEdge (q*r) hqr).1
  rw [bEven] at hed
  rw [show w=2*(q*r) from rfl,hed] at hh
  exact hh

/-- For this sign the first nonzero coefficient determines the gap length. -/
theorem candidateMinus (d q r u : ℕ) (hq : Odd q) (hr : Odd r)
    (h1 : r^2<2^(d+3)) (h2 : 2*(q*r)<2^(d+3))
    (h0 : 2^(d+2)≤r^2 ∨ 2^(d+2)≤2*(q*r))
    (he : B ((2^(d+3+u)*q-r)^2)=B (2^(d+3+u)*q-r)^2) :
    let p : ℕ := if 2^(d+2)≤2*(q*r) then 1 else 2
    ∃ Z : ℤ[X], B (r^2)*(B (q*r) + (1-X)*B ((q*r)-1))*(B (q^2) + (1-X)*B ((q^2)-1))-B r^2*(B (q) + (1-X)*B ((q)-1))^2=X^(u+p)*Z ∧ 0<Z.eval 0 := by
  let p : ℕ := if 2^(d+2)≤2*(q*r) then 1 else 2
  let w := 2*(q*r)
  let a := 2^(d+3+u)*q^2-w
  have hq' : 0<q := by obtain ⟨j,hj⟩:=hq; omega
  have hr' : 0<r := by obtain ⟨j,hj⟩:=hr; omega
  have hqr : 0<q*r := by positivity
  have hq2 : 0<q^2 := by positivity
  have hr0 : r≤2^(d+3) := le_trans (Nat.le_mul_of_pos_left r hq') (by omega)
  have hw0 : w-1 ≤ 2^(d+3) := by dsimp [w]; omega
  obtain ⟨R,W,Y,T,hR,hW,hY,hT,ht⟩ := edge_unique_data d q r (w-1) hq hr
    (Or.inr rfl) h1 h2 h0
  have hk := normMinus (d+3) u q r hq' hr0
  have hi := normMinus (d+3) u (q^2) w hq2 h2.le
  have hj := normMinus (d+3) u (q^2) (w-1) hq2 hw0
  have hg := normPlus (d+3) u a (r^2) h1.le
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show d+3≤d+3+u by omega)
  have hrr := le_trans hr0 (le_trans hpow (Nat.le_mul_of_pos_right _ hq'))
  have hww : w ≤ 2^(d+3+u)*q^2 := le_trans h2.le (le_trans hpow (Nat.le_mul_of_pos_right _ hq2))
  have ha : (2^(d+3+u)*q-r)^2=2^(d+3+u)*a+r^2 := by
    dsimp [a]
    apply Int.ofNat_inj.mp
    rw [Nat.cast_pow,Nat.cast_sub hrr,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hww]
    dsimp [w]
    ring
  have haw : 2^(d+3+u)*q^2-(w-1)=a+1 := by
    have hw : 0<w := by dsimp [w]; omega
    dsimp [a]; omega
  rw [ha] at he
  rw [hR] at hk
  rw [show 2^(d+3+u)*q^2-w=a from rfl,show w=2*(q*r) from rfl,hW,bEven] at hi
  rw [haw,hY] at hj
  have hh := low_term (u:=u) (p:=p) hT hk hi hj hg he
    (oddAtZero (hq.pow (n:=2))) (oddAtZero (hq.mul hr))
    (edgeZero (hq.pow (n:=2))).2 (oddAtZero (hr.pow (n:=2))) ht
  have hed := (evenEdge (q*r) hqr).2
  rw [bEven] at hed
  rw [show w=2*(q*r) from rfl,hed] at hh
  exact hh

theorem first_width {q r m : ℕ} (hq : Odd q) (hr : Odd r)
    (hf : ¬ (q=1 ∧ r=1)) (hs : r^2<2^m) (hc : 2*(q*r)<2^m) :
    ∃ d : ℕ, r^2<2^(d+3) ∧ 2*(q*r)<2^(d+3) ∧
      (2^(d+2)≤r^2 ∨ 2^(d+2)≤2*(q*r)) ∧
      ∀ n : ℕ, r^2<2^n → 2*(q*r)<2^n → d+3 ≤ n := by
  have hx : ∃ z : ℕ, r^2<2^z ∧ 2*(q*r)<2^z := ⟨m,hs,hc⟩
  let z := Nat.find hx
  have hz : r^2<2^z ∧ 2*(q*r)<2^z := Nat.find_spec hx
  have hm (n : ℕ) (h : r^2<2^n ∧ 2*(q*r)<2^n) : z ≤ n := Nat.find_min' hx h
  have hq' : 0<q := by obtain ⟨a,ha⟩:=hq; omega
  have hr' : 0<r := by obtain ⟨a,ha⟩:=hr; omega
  have hp : 2 ≤ q*r := by
    have := Nat.le_mul_of_pos_right q hr'
    have := Nat.le_mul_of_pos_left r hq'
    omega
  have h3 : 3≤z := by
    by_contra! h3
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (show z≤2 by omega)
    norm_num at hh
    omega
  refine ⟨z-3,?_,?_,?_,?_⟩
  · rw [Nat.sub_add_cancel h3]; exact hz.1
  · rw [Nat.sub_add_cancel h3]; exact hz.2
  · by_contra! h
    have hh := hm (z-3+2) h
    omega
  · intro n hs' hc'
    rw [Nat.sub_add_cancel h3]
    exact hm n ⟨hs',hc'⟩

theorem firstDegree {Z A : ℤ[X]} {i : ℕ} (h : A=X^i*Z) (hz : 0<Z.eval 0) :
    A.natTrailingDegree=i := by
  have hn : Z≠0 := by intro he; simp [he] at hz
  have he : Z.natTrailingDegree=0 := by
    rw [natTrailingDegree_eq_zero]
    exact Or.inr (by simpa [coeff_zero_eq_eval_zero] using hz.ne')
  rw [h,mul_comm,natTrailingDegree_mul_X_pow hn,he,zero_add]

/-- Reconstruct the exponent without a search, using just the two end words. -/
theorem read_gap {q r m : ℕ} (hq : Odd q) (hr : Odd r)
    (hf : ¬ (q=1 ∧ r=1)) (hs : r^2<2^m) (hc : 2*(q*r)<2^m) :
    let l := Nat.log 2 (max (r^2) (2*(q*r)))
    let p : ℕ := if 2^l≤2*(q*r) then 1 else 2
    let A := B (r^2)*(B (q*r) + (1-X)*B ((q*r)+1))*(B (q^2) + (1-X)*B ((q^2)+1))-B r^2*(B (q) + (1-X)*B ((q)+1))^2
    let E := B (r^2)*(B (q*r) + (1-X)*B ((q*r)-1))*(B (q^2) + (1-X)*B ((q^2)-1))-B r^2*(B (q) + (1-X)*B ((q)-1))^2
    (B ((2^m*q+r)^2)=B (2^m*q+r)^2 → m=l+1+(A.natTrailingDegree-p)) ∧
    (B ((2^m*q-r)^2)=B (2^m*q-r)^2 → m=l+1+(E.natTrailingDegree-p)) := by
  obtain ⟨d,h1,h2,h0,hle⟩ := first_width hq hr hf hs hc
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (hle m hs hc)
  have hl : Nat.log 2 (max (r^2) (2*(q*r)))=d+2 :=
    Nat.log_eq_of_pow_le_of_lt_pow (le_max_iff.mpr h0) (max_lt h1 h2)
  dsimp only
  rw [hl]
  constructor
  · intro he
    obtain ⟨Z,he',hz⟩ := candidatePlus d q r u hq hr h1 h2 h0 he
    rw [firstDegree he' hz]
    omega
  · intro he
    obtain ⟨Z,he',hz⟩ := candidateMinus d q r u hq hr h1 h2 h0 he
    rw [firstDegree he' hz]
    omega

theorem evalThree (m a : ℕ) :
    2*(B (2^m*a+1)).eval 3 = ((3:ℤ)^m-1)*(B a).eval 3 + 2*(B (a+1)).eval 3 := by
  have h := congrArg (fun P : ℤ[X] => P.eval 3) (normPlus 0 m a 1 (by decide))
  simp only [Nat.zero_add,pow_zero,Nat.sub_self,show B 0=0 by simp [B],
    show B 1=1 by simp [B],eval_add,eval_sub,eval_mul,eval_X,eval_pow,eval_zero,eval_one] at h
  linarith only [h]

theorem evalThreeUnit (m : ℕ) : 2*(B (2^m+1)).eval 3=(3:ℤ)^m+5 := by
  have h := evalThree m 1
  simp only [mul_one,show B 1=1 by simp [B],show B (1+1)=X by simp [B],
    eval_X,eval_one] at h
  linarith

theorem unit_exclusion (m : ℕ) : B ((2^(m+2)+1)^2) ≠ B (2^(m+2)+1)^2 := by
  intro h
  have h' := congrArg (fun P : ℤ[X] => P.eval 3) h
  have hh : (2^(m+2)+1)^2=2^(m+2+1)*(2^(m+1)+1)+1 := by
    rw [pow_succ 2 (m+2), pow_succ 2 (m+1)]
    ring
  simp only [eval_pow,hh] at h'
  have hs := evalThree (m+2+1) (2^(m+1)+1)
  rw [h',show 2^(m+1)+1+1=2*(2^m+1) by rw [pow_succ]; ring,bEven,eval_mul,eval_X] at hs
  have h1 := evalThreeUnit m
  have h2 := evalThreeUnit (m+1)
  have h3 := evalThreeUnit (m+2)
  have h4 := congrArg (fun x : ℤ => x^2) h3
  simp only [pow_succ] at hs h2 h4
  have h5 := congrArg (fun x : ℤ => (3:ℤ)^m*x) h2
  have h6 : (0:ℤ)<3^m := by positivity
  linarith only [h1,h2,h4,h5,h6,hs]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a391251_R1.H1 := by
  intro sep pos neg k hk he
  by_cases hs : 3 < k
  · obtain ⟨q,r,m,hq,hr,ha,hb,hk'⟩ := sep k hs hk he
    by_cases hu : q=1 ∧ r=1
    · obtain ⟨rfl,rfl⟩ := hu
      have hm : 2 ≤ m := by
        by_contra! h
        interval_cases m <;> norm_num at hb
      rcases hk' with h|h
      · rw [h,mul_one,show m=m-2+2 by omega] at he
        exact False.elim (unit_exclusion (m-2) he)
      · right
        refine ⟨m-1,?_⟩
        rw [h,mul_one,show m-1+1=m by omega]
    have hh := read_gap hq hr hu ha hb
    rcases hk' with h|h
    · subst k
      have hm := hh.1 he
      rw [hm] at he
      exact False.elim (pos q r hq hr hu he)
    · subst k
      have hm := hh.2 he
      rw [hm] at he ⊢
      exact Or.inl (neg q r hq hr hu he)
  · obtain ⟨a,ha⟩ := hk
    right
    have h : k=1 ∨ k=3 := by omega
    rcases h with h|h
    · exact ⟨0,by norm_num [h]⟩
    · exact ⟨1,by norm_num [h]⟩

end OMA.R_oeis_a391251_R1_H1_R1
