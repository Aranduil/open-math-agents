import OMAReductions.R_oeis_a082467_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a082467.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 1623 (cases in [1474, 1623]). -/

namespace OMA.R_oeis_a082467_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1474 (h1 : ¬ Nat.Prime 1474) (h2 : ¬ Nat.Prime (2 * 1474 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1474 :=
  ⟨31, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 (h1 : ¬ Nat.Prime 1475) (h2 : ¬ Nat.Prime (2 * 1475 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1475 :=
  ⟨11, 2939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 (h1 : ¬ Nat.Prime 1476) (h2 : ¬ Nat.Prime (2 * 1476 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1476 :=
  ⟨13, 2939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 (h1 : ¬ Nat.Prime 1477) (h2 : ¬ Nat.Prime (2 * 1477 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1477 :=
  ⟨37, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 (h1 : ¬ Nat.Prime 1478) (h2 : ¬ Nat.Prime (2 * 1478 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1478 :=
  ⟨3, 2953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 (h1 : ¬ Nat.Prime 1479) (h2 : ¬ Nat.Prime (2 * 1479 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1479 :=
  ⟨5, 2953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 (h1 : ¬ Nat.Prime 1480) (h2 : ¬ Nat.Prime (2 * 1480 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1480 :=
  ⟨3, 2957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 (h1 : ¬ Nat.Prime 1481) (h2 : ¬ Nat.Prime (2 * 1481 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1481 :=
  ⟨5, 2957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 (h1 : ¬ Nat.Prime 1482) (h2 : ¬ Nat.Prime (2 * 1482 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1482 :=
  ⟨7, 2957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 (h1 : ¬ Nat.Prime 1483) (h2 : ¬ Nat.Prime (2 * 1483 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1483 :=
  ⟨3, 2963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 (h1 : ¬ Nat.Prime 1484) (h2 : ¬ Nat.Prime (2 * 1484 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1484 :=
  ⟨5, 2963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 (h1 : ¬ Nat.Prime 1485) (h2 : ¬ Nat.Prime (2 * 1485 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1485 :=
  ⟨7, 2963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 (h1 : ¬ Nat.Prime 1486) (h2 : ¬ Nat.Prime (2 * 1486 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1486 :=
  ⟨3, 2969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 (h1 : ¬ Nat.Prime 1487) (h2 : ¬ Nat.Prime (2 * 1487 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1487 :=
  ⟨3, 2971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 (h1 : ¬ Nat.Prime 1488) (h2 : ¬ Nat.Prime (2 * 1488 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1488 :=
  ⟨5, 2971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 (h1 : ¬ Nat.Prime 1489) (h2 : ¬ Nat.Prime (2 * 1489 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1489 :=
  ⟨7, 2971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 (h1 : ¬ Nat.Prime 1490) (h2 : ¬ Nat.Prime (2 * 1490 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1490 :=
  ⟨11, 2969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 (h1 : ¬ Nat.Prime 1491) (h2 : ¬ Nat.Prime (2 * 1491 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1491 :=
  ⟨11, 2971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 (h1 : ¬ Nat.Prime 1492) (h2 : ¬ Nat.Prime (2 * 1492 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1492 :=
  ⟨13, 2971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 (h1 : ¬ Nat.Prime 1493) (h2 : ¬ Nat.Prime (2 * 1493 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1493 :=
  ⟨17, 2969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 (h1 : ¬ Nat.Prime 1494) (h2 : ¬ Nat.Prime (2 * 1494 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1494 :=
  ⟨17, 2971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 (h1 : ¬ Nat.Prime 1495) (h2 : ¬ Nat.Prime (2 * 1495 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1495 :=
  ⟨19, 2971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 (h1 : ¬ Nat.Prime 1496) (h2 : ¬ Nat.Prime (2 * 1496 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1496 :=
  ⟨23, 2969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 (h1 : ¬ Nat.Prime 1497) (h2 : ¬ Nat.Prime (2 * 1497 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1497 :=
  ⟨23, 2971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 (h1 : ¬ Nat.Prime 1498) (h2 : ¬ Nat.Prime (2 * 1498 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1498 :=
  ⟨43, 2953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 (h1 : ¬ Nat.Prime 1499) (h2 : ¬ Nat.Prime (2 * 1499 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1499 :=
  ⟨29, 2969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 (h1 : ¬ Nat.Prime 1500) (h2 : ¬ Nat.Prime (2 * 1500 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1500 :=
  ⟨29, 2971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 (h1 : ¬ Nat.Prime 1501) (h2 : ¬ Nat.Prime (2 * 1501 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1501 :=
  ⟨3, 2999, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 (h1 : ¬ Nat.Prime 1502) (h2 : ¬ Nat.Prime (2 * 1502 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1502 :=
  ⟨3, 3001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 (h1 : ¬ Nat.Prime 1503) (h2 : ¬ Nat.Prime (2 * 1503 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1503 :=
  ⟨5, 3001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 (h1 : ¬ Nat.Prime 1504) (h2 : ¬ Nat.Prime (2 * 1504 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1504 :=
  ⟨7, 3001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 (h1 : ¬ Nat.Prime 1505) (h2 : ¬ Nat.Prime (2 * 1505 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1505 :=
  ⟨11, 2999, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 (h1 : ¬ Nat.Prime 1506) (h2 : ¬ Nat.Prime (2 * 1506 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1506 :=
  ⟨11, 3001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 (h1 : ¬ Nat.Prime 1507) (h2 : ¬ Nat.Prime (2 * 1507 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1507 :=
  ⟨3, 3011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 (h1 : ¬ Nat.Prime 1508) (h2 : ¬ Nat.Prime (2 * 1508 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1508 :=
  ⟨5, 3011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 (h1 : ¬ Nat.Prime 1509) (h2 : ¬ Nat.Prime (2 * 1509 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1509 :=
  ⟨7, 3011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 (h1 : ¬ Nat.Prime 1510) (h2 : ¬ Nat.Prime (2 * 1510 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1510 :=
  ⟨19, 3001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 (h1 : ¬ Nat.Prime 1511) (h2 : ¬ Nat.Prime (2 * 1511 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1511 :=
  ⟨3, 3019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 (h1 : ¬ Nat.Prime 1512) (h2 : ¬ Nat.Prime (2 * 1512 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1512 :=
  ⟨5, 3019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 (h1 : ¬ Nat.Prime 1513) (h2 : ¬ Nat.Prime (2 * 1513 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1513 :=
  ⟨3, 3023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 (h1 : ¬ Nat.Prime 1514) (h2 : ¬ Nat.Prime (2 * 1514 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1514 :=
  ⟨5, 3023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 (h1 : ¬ Nat.Prime 1515) (h2 : ¬ Nat.Prime (2 * 1515 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1515 :=
  ⟨7, 3023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 (h1 : ¬ Nat.Prime 1516) (h2 : ¬ Nat.Prime (2 * 1516 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1516 :=
  ⟨13, 3019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 (h1 : ¬ Nat.Prime 1517) (h2 : ¬ Nat.Prime (2 * 1517 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1517 :=
  ⟨11, 3023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 (h1 : ¬ Nat.Prime 1518) (h2 : ¬ Nat.Prime (2 * 1518 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1518 :=
  ⟨13, 3023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 (h1 : ¬ Nat.Prime 1519) (h2 : ¬ Nat.Prime (2 * 1519 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1519 :=
  ⟨19, 3019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 (h1 : ¬ Nat.Prime 1520) (h2 : ¬ Nat.Prime (2 * 1520 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1520 :=
  ⟨3, 3037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 (h1 : ¬ Nat.Prime 1521) (h2 : ¬ Nat.Prime (2 * 1521 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1521 :=
  ⟨5, 3037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 (h1 : ¬ Nat.Prime 1522) (h2 : ¬ Nat.Prime (2 * 1522 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1522 :=
  ⟨3, 3041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 (h1 : ¬ Nat.Prime 1523) (h2 : ¬ Nat.Prime (2 * 1523 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1523 :=
  ⟨5, 3041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 (h1 : ¬ Nat.Prime 1524) (h2 : ¬ Nat.Prime (2 * 1524 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1524 :=
  ⟨7, 3041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 (h1 : ¬ Nat.Prime 1525) (h2 : ¬ Nat.Prime (2 * 1525 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1525 :=
  ⟨13, 3037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 (h1 : ¬ Nat.Prime 1526) (h2 : ¬ Nat.Prime (2 * 1526 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1526 :=
  ⟨3, 3049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 (h1 : ¬ Nat.Prime 1527) (h2 : ¬ Nat.Prime (2 * 1527 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1527 :=
  ⟨5, 3049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 (h1 : ¬ Nat.Prime 1528) (h2 : ¬ Nat.Prime (2 * 1528 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1528 :=
  ⟨7, 3049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 (h1 : ¬ Nat.Prime 1529) (h2 : ¬ Nat.Prime (2 * 1529 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1529 :=
  ⟨17, 3041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 (h1 : ¬ Nat.Prime 1530) (h2 : ¬ Nat.Prime (2 * 1530 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1530 :=
  ⟨11, 3049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 (h1 : ¬ Nat.Prime 1531) (h2 : ¬ Nat.Prime (2 * 1531 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1531 :=
  ⟨13, 3049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 (h1 : ¬ Nat.Prime 1532) (h2 : ¬ Nat.Prime (2 * 1532 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1532 :=
  ⟨3, 3061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 (h1 : ¬ Nat.Prime 1533) (h2 : ¬ Nat.Prime (2 * 1533 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1533 :=
  ⟨5, 3061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 (h1 : ¬ Nat.Prime 1534) (h2 : ¬ Nat.Prime (2 * 1534 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1534 :=
  ⟨7, 3061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 (h1 : ¬ Nat.Prime 1535) (h2 : ¬ Nat.Prime (2 * 1535 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1535 :=
  ⟨3, 3067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 (h1 : ¬ Nat.Prime 1536) (h2 : ¬ Nat.Prime (2 * 1536 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1536 :=
  ⟨5, 3067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 (h1 : ¬ Nat.Prime 1537) (h2 : ¬ Nat.Prime (2 * 1537 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1537 :=
  ⟨7, 3067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 (h1 : ¬ Nat.Prime 1538) (h2 : ¬ Nat.Prime (2 * 1538 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1538 :=
  ⟨53, 3023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 (h1 : ¬ Nat.Prime 1539) (h2 : ¬ Nat.Prime (2 * 1539 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1539 :=
  ⟨11, 3067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 (h1 : ¬ Nat.Prime 1540) (h2 : ¬ Nat.Prime (2 * 1540 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1540 :=
  ⟨13, 3067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 (h1 : ¬ Nat.Prime 1541) (h2 : ¬ Nat.Prime (2 * 1541 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1541 :=
  ⟨3, 3079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 (h1 : ¬ Nat.Prime 1542) (h2 : ¬ Nat.Prime (2 * 1542 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1542 :=
  ⟨5, 3079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 (h1 : ¬ Nat.Prime 1543) (h2 : ¬ Nat.Prime (2 * 1543 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1543 :=
  ⟨3, 3083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 (h1 : ¬ Nat.Prime 1544) (h2 : ¬ Nat.Prime (2 * 1544 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1544 :=
  ⟨5, 3083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 (h1 : ¬ Nat.Prime 1545) (h2 : ¬ Nat.Prime (2 * 1545 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1545 :=
  ⟨7, 3083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 (h1 : ¬ Nat.Prime 1546) (h2 : ¬ Nat.Prime (2 * 1546 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1546 :=
  ⟨3, 3089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 (h1 : ¬ Nat.Prime 1547) (h2 : ¬ Nat.Prime (2 * 1547 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1547 :=
  ⟨5, 3089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 (h1 : ¬ Nat.Prime 1548) (h2 : ¬ Nat.Prime (2 * 1548 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1548 :=
  ⟨7, 3089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 (h1 : ¬ Nat.Prime 1549) (h2 : ¬ Nat.Prime (2 * 1549 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1549 :=
  ⟨19, 3079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 (h1 : ¬ Nat.Prime 1550) (h2 : ¬ Nat.Prime (2 * 1550 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1550 :=
  ⟨11, 3089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 (h1 : ¬ Nat.Prime 1551) (h2 : ¬ Nat.Prime (2 * 1551 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1551 :=
  ⟨13, 3089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 (h1 : ¬ Nat.Prime 1552) (h2 : ¬ Nat.Prime (2 * 1552 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1552 :=
  ⟨37, 3067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 (h1 : ¬ Nat.Prime 1553) (h2 : ¬ Nat.Prime (2 * 1553 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1553 :=
  ⟨17, 3089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 (h1 : ¬ Nat.Prime 1554) (h2 : ¬ Nat.Prime (2 * 1554 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1554 :=
  ⟨19, 3089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 (h1 : ¬ Nat.Prime 1555) (h2 : ¬ Nat.Prime (2 * 1555 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1555 :=
  ⟨31, 3079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 (h1 : ¬ Nat.Prime 1556) (h2 : ¬ Nat.Prime (2 * 1556 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1556 :=
  ⟨3, 3109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 (h1 : ¬ Nat.Prime 1557) (h2 : ¬ Nat.Prime (2 * 1557 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1557 :=
  ⟨5, 3109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 (h1 : ¬ Nat.Prime 1558) (h2 : ¬ Nat.Prime (2 * 1558 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1558 :=
  ⟨7, 3109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 (h1 : ¬ Nat.Prime 1559) (h2 : ¬ Nat.Prime (2 * 1559 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1559 :=
  ⟨29, 3089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 (h1 : ¬ Nat.Prime 1560) (h2 : ¬ Nat.Prime (2 * 1560 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1560 :=
  ⟨11, 3109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 (h1 : ¬ Nat.Prime 1561) (h2 : ¬ Nat.Prime (2 * 1561 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1561 :=
  ⟨3, 3119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 (h1 : ¬ Nat.Prime 1562) (h2 : ¬ Nat.Prime (2 * 1562 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1562 :=
  ⟨3, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 (h1 : ¬ Nat.Prime 1563) (h2 : ¬ Nat.Prime (2 * 1563 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1563 :=
  ⟨5, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 (h1 : ¬ Nat.Prime 1564) (h2 : ¬ Nat.Prime (2 * 1564 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1564 :=
  ⟨7, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 (h1 : ¬ Nat.Prime 1565) (h2 : ¬ Nat.Prime (2 * 1565 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1565 :=
  ⟨11, 3119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 (h1 : ¬ Nat.Prime 1566) (h2 : ¬ Nat.Prime (2 * 1566 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1566 :=
  ⟨11, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 (h1 : ¬ Nat.Prime 1567) (h2 : ¬ Nat.Prime (2 * 1567 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1567 :=
  ⟨13, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 (h1 : ¬ Nat.Prime 1568) (h2 : ¬ Nat.Prime (2 * 1568 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1568 :=
  ⟨17, 3119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 (h1 : ¬ Nat.Prime 1569) (h2 : ¬ Nat.Prime (2 * 1569 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1569 :=
  ⟨17, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 (h1 : ¬ Nat.Prime 1570) (h2 : ¬ Nat.Prime (2 * 1570 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1570 :=
  ⟨3, 3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 (h1 : ¬ Nat.Prime 1571) (h2 : ¬ Nat.Prime (2 * 1571 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1571 :=
  ⟨5, 3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 (h1 : ¬ Nat.Prime 1572) (h2 : ¬ Nat.Prime (2 * 1572 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1572 :=
  ⟨7, 3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 (h1 : ¬ Nat.Prime 1573) (h2 : ¬ Nat.Prime (2 * 1573 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1573 :=
  ⟨37, 3109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 (h1 : ¬ Nat.Prime 1574) (h2 : ¬ Nat.Prime (2 * 1574 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1574 :=
  ⟨11, 3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 (h1 : ¬ Nat.Prime 1575) (h2 : ¬ Nat.Prime (2 * 1575 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1575 :=
  ⟨13, 3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 (h1 : ¬ Nat.Prime 1576) (h2 : ¬ Nat.Prime (2 * 1576 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1576 :=
  ⟨31, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 (h1 : ¬ Nat.Prime 1577) (h2 : ¬ Nat.Prime (2 * 1577 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1577 :=
  ⟨17, 3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 (h1 : ¬ Nat.Prime 1578) (h2 : ¬ Nat.Prime (2 * 1578 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1578 :=
  ⟨19, 3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 (h1 : ¬ Nat.Prime 1579) (h2 : ¬ Nat.Prime (2 * 1579 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1579 :=
  ⟨37, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 (h1 : ¬ Nat.Prime 1580) (h2 : ¬ Nat.Prime (2 * 1580 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1580 :=
  ⟨23, 3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 (h1 : ¬ Nat.Prime 1581) (h2 : ¬ Nat.Prime (2 * 1581 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1581 :=
  ⟨41, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 (h1 : ¬ Nat.Prime 1582) (h2 : ¬ Nat.Prime (2 * 1582 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1582 :=
  ⟨43, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 (h1 : ¬ Nat.Prime 1583) (h2 : ¬ Nat.Prime (2 * 1583 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1583 :=
  ⟨3, 3163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 (h1 : ¬ Nat.Prime 1584) (h2 : ¬ Nat.Prime (2 * 1584 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1584 :=
  ⟨5, 3163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 (h1 : ¬ Nat.Prime 1585) (h2 : ¬ Nat.Prime (2 * 1585 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1585 :=
  ⟨3, 3167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 (h1 : ¬ Nat.Prime 1586) (h2 : ¬ Nat.Prime (2 * 1586 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1586 :=
  ⟨3, 3169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 (h1 : ¬ Nat.Prime 1587) (h2 : ¬ Nat.Prime (2 * 1587 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1587 :=
  ⟨5, 3169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 (h1 : ¬ Nat.Prime 1588) (h2 : ¬ Nat.Prime (2 * 1588 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1588 :=
  ⟨7, 3169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 (h1 : ¬ Nat.Prime 1589) (h2 : ¬ Nat.Prime (2 * 1589 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1589 :=
  ⟨11, 3167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 (h1 : ¬ Nat.Prime 1590) (h2 : ¬ Nat.Prime (2 * 1590 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1590 :=
  ⟨11, 3169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 (h1 : ¬ Nat.Prime 1591) (h2 : ¬ Nat.Prime (2 * 1591 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1591 :=
  ⟨13, 3169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 (h1 : ¬ Nat.Prime 1592) (h2 : ¬ Nat.Prime (2 * 1592 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1592 :=
  ⟨3, 3181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 (h1 : ¬ Nat.Prime 1593) (h2 : ¬ Nat.Prime (2 * 1593 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1593 :=
  ⟨5, 3181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 (h1 : ¬ Nat.Prime 1594) (h2 : ¬ Nat.Prime (2 * 1594 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1594 :=
  ⟨7, 3181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 (h1 : ¬ Nat.Prime 1595) (h2 : ¬ Nat.Prime (2 * 1595 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1595 :=
  ⟨3, 3187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 (h1 : ¬ Nat.Prime 1596) (h2 : ¬ Nat.Prime (2 * 1596 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1596 :=
  ⟨5, 3187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 (h1 : ¬ Nat.Prime 1597) (h2 : ¬ Nat.Prime (2 * 1597 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1597 :=
  ⟨3, 3191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 (h1 : ¬ Nat.Prime 1598) (h2 : ¬ Nat.Prime (2 * 1598 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1598 :=
  ⟨5, 3191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 (h1 : ¬ Nat.Prime 1599) (h2 : ¬ Nat.Prime (2 * 1599 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1599 :=
  ⟨7, 3191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 (h1 : ¬ Nat.Prime 1600) (h2 : ¬ Nat.Prime (2 * 1600 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1600 :=
  ⟨13, 3187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1601 (h1 : ¬ Nat.Prime 1601) (h2 : ¬ Nat.Prime (2 * 1601 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1601 :=
  ⟨11, 3191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 (h1 : ¬ Nat.Prime 1602) (h2 : ¬ Nat.Prime (2 * 1602 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1602 :=
  ⟨13, 3191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 (h1 : ¬ Nat.Prime 1603) (h2 : ¬ Nat.Prime (2 * 1603 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1603 :=
  ⟨3, 3203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 (h1 : ¬ Nat.Prime 1604) (h2 : ¬ Nat.Prime (2 * 1604 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1604 :=
  ⟨5, 3203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 (h1 : ¬ Nat.Prime 1605) (h2 : ¬ Nat.Prime (2 * 1605 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1605 :=
  ⟨7, 3203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 (h1 : ¬ Nat.Prime 1606) (h2 : ¬ Nat.Prime (2 * 1606 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1606 :=
  ⟨3, 3209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 (h1 : ¬ Nat.Prime 1607) (h2 : ¬ Nat.Prime (2 * 1607 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1607 :=
  ⟨5, 3209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 (h1 : ¬ Nat.Prime 1608) (h2 : ¬ Nat.Prime (2 * 1608 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1608 :=
  ⟨7, 3209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 (h1 : ¬ Nat.Prime 1609) (h2 : ¬ Nat.Prime (2 * 1609 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1609 :=
  ⟨31, 3187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 (h1 : ¬ Nat.Prime 1610) (h2 : ¬ Nat.Prime (2 * 1610 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1610 :=
  ⟨3, 3217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 (h1 : ¬ Nat.Prime 1611) (h2 : ¬ Nat.Prime (2 * 1611 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1611 :=
  ⟨5, 3217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 (h1 : ¬ Nat.Prime 1612) (h2 : ¬ Nat.Prime (2 * 1612 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1612 :=
  ⟨3, 3221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 (h1 : ¬ Nat.Prime 1613) (h2 : ¬ Nat.Prime (2 * 1613 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1613 :=
  ⟨5, 3221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 (h1 : ¬ Nat.Prime 1614) (h2 : ¬ Nat.Prime (2 * 1614 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1614 :=
  ⟨7, 3221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 (h1 : ¬ Nat.Prime 1615) (h2 : ¬ Nat.Prime (2 * 1615 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1615 :=
  ⟨13, 3217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 (h1 : ¬ Nat.Prime 1616) (h2 : ¬ Nat.Prime (2 * 1616 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1616 :=
  ⟨3, 3229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 (h1 : ¬ Nat.Prime 1617) (h2 : ¬ Nat.Prime (2 * 1617 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1617 :=
  ⟨5, 3229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 (h1 : ¬ Nat.Prime 1618) (h2 : ¬ Nat.Prime (2 * 1618 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1618 :=
  ⟨7, 3229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 (h1 : ¬ Nat.Prime 1619) (h2 : ¬ Nat.Prime (2 * 1619 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1619 :=
  ⟨17, 3221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 (h1 : ¬ Nat.Prime 1620) (h2 : ¬ Nat.Prime (2 * 1620 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1620 :=
  ⟨11, 3229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 (h1 : ¬ Nat.Prime 1621) (h2 : ¬ Nat.Prime (2 * 1621 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1621 :=
  ⟨13, 3229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 (h1 : ¬ Nat.Prime 1622) (h2 : ¬ Nat.Prime (2 * 1622 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1622 :=
  ⟨23, 3221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 (h1 : ¬ Nat.Prime 1623) (h2 : ¬ Nat.Prime (2 * 1623 - 3)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1623 :=
  ⟨17, 3229, by norm_num, by norm_num, by norm_num⟩

private theorem block_1474_1498 (n : ℕ) (hlo : 1474 ≤ n) (hhi : n ≤ 1498) (h0 : ¬ Nat.Prime n) (h1 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1474 h0 h1
  · exact exists_1475 h0 h1
  · exact exists_1476 h0 h1
  · exact exists_1477 h0 h1
  · exact exists_1478 h0 h1
  · exact exists_1479 h0 h1
  · exact exists_1480 h0 h1
  · exact exists_1481 h0 h1
  · exact exists_1482 h0 h1
  · exact exists_1483 h0 h1
  · exact exists_1484 h0 h1
  · exact exists_1485 h0 h1
  · exact exists_1486 h0 h1
  · exact exists_1487 h0 h1
  · exact exists_1488 h0 h1
  · exact exists_1489 h0 h1
  · exact exists_1490 h0 h1
  · exact exists_1491 h0 h1
  · exact exists_1492 h0 h1
  · exact exists_1493 h0 h1
  · exact exists_1494 h0 h1
  · exact exists_1495 h0 h1
  · exact exists_1496 h0 h1
  · exact exists_1497 h0 h1
  · exact exists_1498 h0 h1
private theorem block_1499_1523 (n : ℕ) (hlo : 1499 ≤ n) (hhi : n ≤ 1523) (h0 : ¬ Nat.Prime n) (h1 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1499 h0 h1
  · exact exists_1500 h0 h1
  · exact exists_1501 h0 h1
  · exact exists_1502 h0 h1
  · exact exists_1503 h0 h1
  · exact exists_1504 h0 h1
  · exact exists_1505 h0 h1
  · exact exists_1506 h0 h1
  · exact exists_1507 h0 h1
  · exact exists_1508 h0 h1
  · exact exists_1509 h0 h1
  · exact exists_1510 h0 h1
  · exact exists_1511 h0 h1
  · exact exists_1512 h0 h1
  · exact exists_1513 h0 h1
  · exact exists_1514 h0 h1
  · exact exists_1515 h0 h1
  · exact exists_1516 h0 h1
  · exact exists_1517 h0 h1
  · exact exists_1518 h0 h1
  · exact exists_1519 h0 h1
  · exact exists_1520 h0 h1
  · exact exists_1521 h0 h1
  · exact exists_1522 h0 h1
  · exact exists_1523 h0 h1
private theorem block_1524_1548 (n : ℕ) (hlo : 1524 ≤ n) (hhi : n ≤ 1548) (h0 : ¬ Nat.Prime n) (h1 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1524 h0 h1
  · exact exists_1525 h0 h1
  · exact exists_1526 h0 h1
  · exact exists_1527 h0 h1
  · exact exists_1528 h0 h1
  · exact exists_1529 h0 h1
  · exact exists_1530 h0 h1
  · exact exists_1531 h0 h1
  · exact exists_1532 h0 h1
  · exact exists_1533 h0 h1
  · exact exists_1534 h0 h1
  · exact exists_1535 h0 h1
  · exact exists_1536 h0 h1
  · exact exists_1537 h0 h1
  · exact exists_1538 h0 h1
  · exact exists_1539 h0 h1
  · exact exists_1540 h0 h1
  · exact exists_1541 h0 h1
  · exact exists_1542 h0 h1
  · exact exists_1543 h0 h1
  · exact exists_1544 h0 h1
  · exact exists_1545 h0 h1
  · exact exists_1546 h0 h1
  · exact exists_1547 h0 h1
  · exact exists_1548 h0 h1
private theorem block_1549_1573 (n : ℕ) (hlo : 1549 ≤ n) (hhi : n ≤ 1573) (h0 : ¬ Nat.Prime n) (h1 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1549 h0 h1
  · exact exists_1550 h0 h1
  · exact exists_1551 h0 h1
  · exact exists_1552 h0 h1
  · exact exists_1553 h0 h1
  · exact exists_1554 h0 h1
  · exact exists_1555 h0 h1
  · exact exists_1556 h0 h1
  · exact exists_1557 h0 h1
  · exact exists_1558 h0 h1
  · exact exists_1559 h0 h1
  · exact exists_1560 h0 h1
  · exact exists_1561 h0 h1
  · exact exists_1562 h0 h1
  · exact exists_1563 h0 h1
  · exact exists_1564 h0 h1
  · exact exists_1565 h0 h1
  · exact exists_1566 h0 h1
  · exact exists_1567 h0 h1
  · exact exists_1568 h0 h1
  · exact exists_1569 h0 h1
  · exact exists_1570 h0 h1
  · exact exists_1571 h0 h1
  · exact exists_1572 h0 h1
  · exact exists_1573 h0 h1
private theorem block_1574_1598 (n : ℕ) (hlo : 1574 ≤ n) (hhi : n ≤ 1598) (h0 : ¬ Nat.Prime n) (h1 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1574 h0 h1
  · exact exists_1575 h0 h1
  · exact exists_1576 h0 h1
  · exact exists_1577 h0 h1
  · exact exists_1578 h0 h1
  · exact exists_1579 h0 h1
  · exact exists_1580 h0 h1
  · exact exists_1581 h0 h1
  · exact exists_1582 h0 h1
  · exact exists_1583 h0 h1
  · exact exists_1584 h0 h1
  · exact exists_1585 h0 h1
  · exact exists_1586 h0 h1
  · exact exists_1587 h0 h1
  · exact exists_1588 h0 h1
  · exact exists_1589 h0 h1
  · exact exists_1590 h0 h1
  · exact exists_1591 h0 h1
  · exact exists_1592 h0 h1
  · exact exists_1593 h0 h1
  · exact exists_1594 h0 h1
  · exact exists_1595 h0 h1
  · exact exists_1596 h0 h1
  · exact exists_1597 h0 h1
  · exact exists_1598 h0 h1
private theorem block_1599_1623 (n : ℕ) (hlo : 1599 ≤ n) (hhi : n ≤ 1623) (h0 : ¬ Nat.Prime n) (h1 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1599 h0 h1
  · exact exists_1600 h0 h1
  · exact exists_1601 h0 h1
  · exact exists_1602 h0 h1
  · exact exists_1603 h0 h1
  · exact exists_1604 h0 h1
  · exact exists_1605 h0 h1
  · exact exists_1606 h0 h1
  · exact exists_1607 h0 h1
  · exact exists_1608 h0 h1
  · exact exists_1609 h0 h1
  · exact exists_1610 h0 h1
  · exact exists_1611 h0 h1
  · exact exists_1612 h0 h1
  · exact exists_1613 h0 h1
  · exact exists_1614 h0 h1
  · exact exists_1615 h0 h1
  · exact exists_1616 h0 h1
  · exact exists_1617 h0 h1
  · exact exists_1618 h0 h1
  · exact exists_1619 h0 h1
  · exact exists_1620 h0 h1
  · exact exists_1621 h0 h1
  · exact exists_1622 h0 h1
  · exact exists_1623 h0 h1

private theorem of_range (n : ℕ) (hlo : 1474 ≤ n) (hN : n ≤ 1623) (h0 : ¬ Nat.Prime n) (h1 : ¬ Nat.Prime (2 * n - 3)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  rcases Nat.lt_or_ge n 1499 with h1499 | h1499
  · exact block_1474_1498 n hlo (Nat.lt_succ_iff.mp h1499) h0 h1
  rcases Nat.lt_or_ge n 1524 with h1524 | h1524
  · exact block_1499_1523 n h1499 (Nat.lt_succ_iff.mp h1524) h0 h1
  rcases Nat.lt_or_ge n 1549 with h1549 | h1549
  · exact block_1524_1548 n h1524 (Nat.lt_succ_iff.mp h1549) h0 h1
  rcases Nat.lt_or_ge n 1574 with h1574 | h1574
  · exact block_1549_1573 n h1549 (Nat.lt_succ_iff.mp h1574) h0 h1
  rcases Nat.lt_or_ge n 1599 with h1599 | h1599
  · exact block_1574_1598 n h1574 (Nat.lt_succ_iff.mp h1599) h0 h1
  exact block_1599_1623 n h1599 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1473 < n → n ≤ 1623 → ¬ Nat.Prime n → ¬ Nat.Prime (2 * n - 3) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

def H2 : Prop := ∀ n : ℕ, 1623 < n → ¬ Nat.Prime n → ¬ Nat.Prime (2 * n - 3) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1474 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a082467_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1623
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a082467_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
