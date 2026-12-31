import OMAStatements.S_oeis_a363594

namespace OMA.R_oeis_a363594_R1

def H1 : Prop := ∃ (A : Type) (M : ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→A) (T : A→A) (S : ℕ→A→Prop),
  ((∀ a b c d e f g h i,
    let w := fun (p x : ℕ) (u : ℕ→ℕ) => Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>0)
      (fun _ r j=>Nat.rec (motive:=fun _=>ℕ) (x+p*j) (fun _ _=>r (j+1)) (u (x+p*j))) 10 1
    let z := fun (q r s t y : ℕ) => 1-(y%q+(y-s))+(1-(y%r+(y-t)))
    let C := w 3 c (fun y=>y.gcd 385-1)
    let D := w 5 d (z 7 11 e f)
    let E := w 7 e (z 5 11 d f)
    let F := w 11 f (z 5 7 d e)
    let G := w 13 g (fun y=>y.gcd 1155-1)
    T (M a b c d e f g h i) =
    if a*b%2≠0 then M b 2 c d e f g (h+1) i else
    if a*b%3≠0 then M b C C d e f g h i else
    if a*b%5≠0 then M b D c D e f g h i else
    if a*b%7≠0 then M b E c d E f g h i else
    if a*b%11≠0 then M b F c d e F g h i else
    if a*b%13≠0 then M b G c d e f G h i else M b 1 c d e f g h (i+1)) ∧
  (∀ n a b c d e f g h i, S n (M a b c d e f g h i) =
    (1020*n<1000*c ∧ 1000*c<1200*n ∧ 1450*n<1000*d ∧ 1000*d<1620*n ∧
    1450*n<1000*e ∧ 1000*e<1620*n ∧ 1450*n<1000*f ∧ 1000*f<1620*n ∧
    800*n<1000*g ∧ 1000*g<980*n ∧ 192*721*n+5553000<1001000*h ∧
    1001000*h+1357000<192*770*n ∧ 10000*i<59*n ∧ (n≤50000 → 10000*i<58*n)))) ∧
  ((let B := fun (n m : ℕ) (x y : A) => T^[m-n] x = y ∧ ∀ j, n+j ≤ m → S (n+j) (T^[j] x)
  let x0 := M 3523 6385 4332 6385 6384 6347 3523 567 17
  let x1 := M 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827
  let x2 := M 11535425 7909767 7909767 11535415 11535440 11535425 6462443 1024740 41649
  let x3 := M 12087717 17627975 12087717 17627975 17627974 17627962 9869977 1565993 63779
  B 4000 3459964 x0 x1 ∧ B 3459964 7261082 x1 x2 ∧ B 7261082 11096137 x2 x3) → OMA.S_oeis_a363594.InSeq 13 ∧ ∀ v : ℕ, 1<v → (∀ p : ℕ, p.Prime → p ∣ v → p≤13 → p=2) → OMA.S_oeis_a363594.InSeq v)

def H2 : Prop := ∀ (A : Type) (M : ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→A) (T : A→A) (S : ℕ→A→Prop),
  ((∀ a b c d e f g h i,
    let w := fun (p x : ℕ) (u : ℕ→ℕ) => Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>0)
      (fun _ r j=>Nat.rec (motive:=fun _=>ℕ) (x+p*j) (fun _ _=>r (j+1)) (u (x+p*j))) 10 1
    let z := fun (q r s t y : ℕ) => 1-(y%q+(y-s))+(1-(y%r+(y-t)))
    let C := w 3 c (fun y=>y.gcd 385-1)
    let D := w 5 d (z 7 11 e f)
    let E := w 7 e (z 5 11 d f)
    let F := w 11 f (z 5 7 d e)
    let G := w 13 g (fun y=>y.gcd 1155-1)
    T (M a b c d e f g h i) =
    if a*b%2≠0 then M b 2 c d e f g (h+1) i else
    if a*b%3≠0 then M b C C d e f g h i else
    if a*b%5≠0 then M b D c D e f g h i else
    if a*b%7≠0 then M b E c d E f g h i else
    if a*b%11≠0 then M b F c d e F g h i else
    if a*b%13≠0 then M b G c d e f G h i else M b 1 c d e f g h (i+1)) ∧
  (∀ n a b c d e f g h i, S n (M a b c d e f g h i) =
    (1020*n<1000*c ∧ 1000*c<1200*n ∧ 1450*n<1000*d ∧ 1000*d<1620*n ∧
    1450*n<1000*e ∧ 1000*e<1620*n ∧ 1450*n<1000*f ∧ 1000*f<1620*n ∧
    800*n<1000*g ∧ 1000*g<980*n ∧ 192*721*n+5553000<1001000*h ∧
    1001000*h+1357000<192*770*n ∧ 10000*i<59*n ∧ (n≤50000 → 10000*i<58*n)))) →
  let B := fun (n m : ℕ) (x y : A) => T^[m-n] x = y ∧ ∀ j, n+j ≤ m → S (n+j) (T^[j] x)
  B 4000 3459964 (M 3523 6385 4332 6385 6384 6347 3523 567 17) (M 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827)

def H3 : Prop := ∀ (A : Type) (M : ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→A) (T : A→A) (S : ℕ→A→Prop),
  ((∀ a b c d e f g h i,
    let w := fun (p x : ℕ) (u : ℕ→ℕ) => Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>0)
      (fun _ r j=>Nat.rec (motive:=fun _=>ℕ) (x+p*j) (fun _ _=>r (j+1)) (u (x+p*j))) 10 1
    let z := fun (q r s t y : ℕ) => 1-(y%q+(y-s))+(1-(y%r+(y-t)))
    let C := w 3 c (fun y=>y.gcd 385-1)
    let D := w 5 d (z 7 11 e f)
    let E := w 7 e (z 5 11 d f)
    let F := w 11 f (z 5 7 d e)
    let G := w 13 g (fun y=>y.gcd 1155-1)
    T (M a b c d e f g h i) =
    if a*b%2≠0 then M b 2 c d e f g (h+1) i else
    if a*b%3≠0 then M b C C d e f g h i else
    if a*b%5≠0 then M b D c D e f g h i else
    if a*b%7≠0 then M b E c d E f g h i else
    if a*b%11≠0 then M b F c d e F g h i else
    if a*b%13≠0 then M b G c d e f G h i else M b 1 c d e f g h (i+1)) ∧
  (∀ n a b c d e f g h i, S n (M a b c d e f g h i) =
    (1020*n<1000*c ∧ 1000*c<1200*n ∧ 1450*n<1000*d ∧ 1000*d<1620*n ∧
    1450*n<1000*e ∧ 1000*e<1620*n ∧ 1450*n<1000*f ∧ 1000*f<1620*n ∧
    800*n<1000*g ∧ 1000*g<980*n ∧ 192*721*n+5553000<1001000*h ∧
    1001000*h+1357000<192*770*n ∧ 10000*i<59*n ∧ (n≤50000 → 10000*i<58*n)))) →
  let B := fun (n m : ℕ) (x y : A) => T^[m-n] x = y ∧ ∀ j, n+j ≤ m → S (n+j) (T^[j] x)
  B 3459964 7261082 (M 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827) (M 11535425 7909767 7909767 11535415 11535440 11535425 6462443 1024740 41649)

def H4 : Prop := ∀ (A : Type) (M : ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→A) (T : A→A) (S : ℕ→A→Prop),
  ((∀ a b c d e f g h i,
    let w := fun (p x : ℕ) (u : ℕ→ℕ) => Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>0)
      (fun _ r j=>Nat.rec (motive:=fun _=>ℕ) (x+p*j) (fun _ _=>r (j+1)) (u (x+p*j))) 10 1
    let z := fun (q r s t y : ℕ) => 1-(y%q+(y-s))+(1-(y%r+(y-t)))
    let C := w 3 c (fun y=>y.gcd 385-1)
    let D := w 5 d (z 7 11 e f)
    let E := w 7 e (z 5 11 d f)
    let F := w 11 f (z 5 7 d e)
    let G := w 13 g (fun y=>y.gcd 1155-1)
    T (M a b c d e f g h i) =
    if a*b%2≠0 then M b 2 c d e f g (h+1) i else
    if a*b%3≠0 then M b C C d e f g h i else
    if a*b%5≠0 then M b D c D e f g h i else
    if a*b%7≠0 then M b E c d E f g h i else
    if a*b%11≠0 then M b F c d e F g h i else
    if a*b%13≠0 then M b G c d e f G h i else M b 1 c d e f g h (i+1)) ∧
  (∀ n a b c d e f g h i, S n (M a b c d e f g h i) =
    (1020*n<1000*c ∧ 1000*c<1200*n ∧ 1450*n<1000*d ∧ 1000*d<1620*n ∧
    1450*n<1000*e ∧ 1000*e<1620*n ∧ 1450*n<1000*f ∧ 1000*f<1620*n ∧
    800*n<1000*g ∧ 1000*g<980*n ∧ 192*721*n+5553000<1001000*h ∧
    1001000*h+1357000<192*770*n ∧ 10000*i<59*n ∧ (n≤50000 → 10000*i<58*n)))) →
  let B := fun (n m : ℕ) (x y : A) => T^[m-n] x = y ∧ ∀ j, n+j ≤ m → S (n+j) (T^[j] x)
  B 7261082 11096137 (M 11535425 7909767 7909767 11535415 11535440 11535425 6462443 1024740 41649) (M 12087717 17627975 12087717 17627975 17627974 17627962 9869977 1565993 63779)


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a363594.main := by
  rintro ⟨A, M, T, S, laws, close⟩ p q r
  obtain ⟨h13, h⟩ := close ⟨p A M T S laws, q A M T S laws, r A M T S laws⟩
  rintro v (⟨j, hj, rfl⟩ | ⟨hv, hex⟩)
  · apply h _ (one_lt_pow₀ (by decide) (by omega : j ≠ 0))
    intro p hp hd _
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
  · by_cases eq : v = 13
    · subst v
      exact h13
    apply h v hv.one_lt
    intro p hp hd hs
    have e := (Nat.prime_dvd_prime_iff_eq hp hv).mp hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hex
    have casesP : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by
      interval_cases p <;> first | decide | exact absurd hp (by decide)
    rcases casesP with h' | h' | h' | h' | h' | h' <;> omega

end OMA.R_oeis_a363594_R1
