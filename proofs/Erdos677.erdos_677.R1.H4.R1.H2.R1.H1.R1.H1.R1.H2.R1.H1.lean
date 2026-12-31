import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156451
-- The high digits alone distinguish the starts above 300. The kernel
-- verifies the decoder on all 601 inputs, including the combined lower range.
set_option maxHeartbeats 3000000 in
private def recover (value : ℕ) : ℕ :=
  let x := value / 100000000
  if x < 21523 then
    if x < 7390 then
      if x < 3955 then
        if x < 2347 then
          if x < 1768 then
            if x < 1442 then
              if x < 1194 then
                if x < 1192 then 300 else 307
                else if x < 1271 then 300 else if x < 1299 then 311 else 300
              else if x < 1534 then
                if x < 1471 then 319 else 300
                else if x < 1539 then 323 else if x < 1731 then 300 else 331
            else if x < 2163 then
              if x < 1868 then
                if x < 1838 then 300 else 335
                else if x < 2066 then 300 else if x < 2096 then 343 else 300
              else if x < 2188 then
                if x < 2177 then 301 else 300
                else if x < 2191 then 347 else if x < 2309 then 300 else 305
          else if x < 2919 then
            if x < 2625 then
              if x < 2518 then
                if x < 2450 then 300 else 355
                else if x < 2590 then 300 else if x < 2621 then 359 else 300
              else if x < 2796 then
                if x < 2717 then 313 else 300
                else if x < 2882 then 317 else if x < 2889 then 300 else 367
            else if x < 3359 then
              if x < 3163 then
                if x < 3048 then 300 else 371
                else if x < 3205 then 325 else if x < 3353 then 300 else 303
              else if x < 3570 then
                if x < 3361 then 300 else if x < 3389 then 329 else 379
                else if x < 3598 then 383 else if x < 3786 then 300 else 337
        else if x < 5390 then
          if x < 4596 then
            if x < 4160 then
              if x < 4014 then
                if x < 3982 then 391 else 300
                else if x < 4064 then 341 else if x < 4117 then 315 else 300
              else if x < 4398 then
                if x < 4236 then 395 else 300
                else if x < 4503 then 302 else if x < 4544 then 349 else 304
            else if x < 4891 then
              if x < 4785 then
                if x < 4764 then 403 else 353
                else if x < 4827 then 300 else if x < 4848 then 407 else 308
              else if x < 5316 then
                if x < 4953 then 327 else if x < 5006 then 300 else 310
                else if x < 5324 then 415 else if x < 5334 then 361 else 314
          else if x < 6415 then
            if x < 5859 then
              if x < 5576 then
                if x < 5505 then 300 else 316
                else if x < 5623 then 419 else if x < 5848 then 365 else 339
              else if x < 6055 then
                if x < 6042 then 320 else 322
                else if x < 6125 then 300 else if x < 6262 then 427 else 373
            else if x < 6948 then
              if x < 6602 then
                if x < 6424 then 431 else 326
                else if x < 6621 then 377 else if x < 6784 then 328 else 300
              else if x < 7244 then
                if x < 7028 then 351 else if x < 7031 then 439 else 332
                else if x < 7327 then 334 else if x < 7352 then 385 else 443
      else if x < 13032 then
        if x < 9892 then
          if x < 8533 then
            if x < 8036 then
              if x < 7684 then
                if x < 7581 then 309 else 300
                else if x < 7713 then 338 else if x < 7912 then 389 else 340
              else if x < 8384 then
                if x < 8209 then 451 else 363
                else if x < 8396 then 344 else if x < 8452 then 455 else 300
            else if x < 9156 then
              if x < 8925 then
                if x < 8628 then 397 else 346
                else if x < 8968 then 321 else if x < 9134 then 401 else 350
              else if x < 9400 then
                if x < 9396 then 463 else 352
                else if x < 9555 then 300 else if x < 9646 then 467 else 375
          else if x < 11277 then
            if x < 10433 then
              if x < 10218 then
                if x < 9938 then 409 else 356
                else if x < 10381 then 358 else if x < 10397 then 413 else 475
              else if x < 10796 then
                if x < 10705 then 300 else 333
                else if x < 10839 then 362 else if x < 11095 then 479 else 364
            else if x < 11968 then
              if x < 11553 then
                if x < 11419 then 387 else 421
                else if x < 11713 then 300 else if x < 11769 then 368 else 487
              else if x < 12692 then
                if x < 12033 then 425 else if x < 12257 then 370 else 491
                else if x < 12759 then 374 else if x < 12769 then 345 else 300
        else if x < 17040 then
          if x < 14948 then
            if x < 13742 then
              if x < 13129 then
                if x < 13122 then 376 else 399
                else if x < 13283 then 433 else if x < 13734 then 499 else 380
              else if x < 14084 then
                if x < 13820 then 437 else 503
                else if x < 14097 then 306 else if x < 14845 then 382 else 386
            else if x < 15506 then
              if x < 15115 then
                if x < 15038 then 511 else 445
                else if x < 15201 then 357 else if x < 15230 then 411 else 388
              else if x < 16025 then
                if x < 15539 then 312 else if x < 15721 then 515 else 449
                else if x < 16435 then 392 else if x < 16776 then 394 else 523
          else if x < 18779 then
            if x < 17715 then
              if x < 17280 then
                if x < 17163 then 318 else 457
                else if x < 17424 then 398 else if x < 17536 then 527 else 423
              else if x < 17922 then
                if x < 17808 then 400 else 369
                else if x < 18612 then 461 else if x < 18693 then 404 else 324
            else if x < 20149 then
              if x < 19488 then
                if x < 19074 then 535 else 406
                else if x < 19521 then 539 else if x < 20025 then 469 else 410
              else if x < 20515 then
                if x < 20363 then 435 else if x < 20472 then 473 else 330
                else if x < 20872 then 412 else if x < 20969 then 381 else 547
    else if x < 56607 then
      if x < 33221 then
        if x < 26637 then
          if x < 24202 then
            if x < 23062 then
              if x < 22041 then
                if x < 21743 then 416 else 551
                else if x < 22132 then 418 else if x < 22384 then 481 else 336
              else if x < 23109 then
                if x < 23065 then 485 else 447
                else if x < 23359 then 422 else if x < 23657 then 559 else 424
            else if x < 25367 then
              if x < 24436 then
                if x < 24344 then 563 else 393
                else if x < 24786 then 342 else if x < 25016 then 428 else 493
              else if x < 26041 then
                if x < 25962 then 430 else 571
                else if x < 26309 then 497 else if x < 26561 then 459 else 434
          else if x < 29788 then
            if x < 28435 then
              if x < 27174 then
                if x < 26879 then 348 else 575
                else if x < 28192 then 436 else if x < 28263 then 505 else 405
              else if x < 28993 then
                if x < 28791 then 440 else 583
                else if x < 29082 then 354 else if x < 29319 then 442 else 509
            else if x < 31683 then
              if x < 30413 then
                if x < 29908 then 587 else 471
                else if x < 31097 then 446 else if x < 31512 then 448 else 360
              else if x < 32671 then
                if x < 31863 then 517 else if x < 32500 then 595 else 452
                else if x < 32920 then 417 else if x < 32943 then 521 else 599
        else if x < 43402 then
          if x < 37818 then
            if x < 35511 then
              if x < 34204 then
                if x < 33890 then 454 else 483
                else if x < 34701 then 366 else if x < 35460 then 458 else 460
              else if x < 37018 then
                if x < 36866 then 529 else 533
                else if x < 37077 then 464 else if x < 37613 then 372 else 429
            else if x < 40300 then
              if x < 39458 then
                if x < 38286 then 466 else 495
                else if x < 39701 then 470 else if x < 40140 then 541 else 378
              else if x < 42910 then
                if x < 41182 then 472 else if x < 42025 then 545 else 476
                else if x < 43127 then 478 else if x < 43136 then 507 else 441
          else if x < 49289 then
            if x < 46872 then
              if x < 44724 then
                if x < 44277 then 384 else 553
                else if x < 45654 then 482 else if x < 45893 then 484 else 557
              else if x < 48445 then
                if x < 47560 then 390 else 488
                else if x < 48537 then 519 else if x < 49266 then 490 else 565
            else if x < 53663 then
              if x < 50561 then
                if x < 50538 then 453 else 494
                else if x < 51026 then 396 else if x < 51563 then 569 else 496
              else if x < 54695 then
                if x < 54276 then 500 else if x < 54479 then 531 else 402
                else if x < 54739 then 577 else if x < 56125 then 502 else 465
      else if x < 101864 then
        if x < 75210 then
          if x < 63699 then
            if x < 60592 then
              if x < 58069 then
                if x < 56941 then 581 else 506
                else if x < 58636 then 508 else if x < 60377 then 408 else 512
              else if x < 61559 then
                if x < 60654 then 589 else 543
                else if x < 62667 then 514 else if x < 63043 then 593 else 414
            else if x < 67747 then
              if x < 65215 then
                if x < 63977 then 477 else 518
                else if x < 67619 then 520 else if x < 67711 then 555 else 420
              else if x < 72070 then
                if x < 69042 then 524 else if x < 71693 then 526 else 530
                else if x < 72651 then 489 else if x < 73048 then 426 else 532
          else if x < 86192 then
            if x < 81298 then
              if x < 77237 then
                if x < 75820 then 567 else 536
                else if x < 77876 then 538 else if x < 80135 then 432 else 542
              else if x < 83397 then
                if x < 81616 then 501 else 544
                else if x < 83467 then 438 else if x < 84644 then 579 else 548
            else if x < 92434 then
              if x < 89354 then
                if x < 89227 then 550 else 444
                else if x < 90970 then 554 else if x < 91449 then 556 else 513
              else if x < 95958 then
                if x < 94272 then 591 else if x < 95378 then 560 else 450
                else if x < 99403 then 562 else if x < 101163 then 566 else 568
        else if x < 157815 then
          if x < 118145 then
            if x < 110337 then
              if x < 104756 then
                if x < 102589 then 456 else 525
                else if x < 106591 then 572 else if x < 108698 then 574 else 462
              else if x < 114789 then
                if x < 112249 then 578 else 580
                else if x < 115895 then 537 else if x < 116153 then 468 else 584
            else if x < 128521 then
              if x < 123467 then
                if x < 122212 then 586 else 590
                else if x < 124287 then 474 else if x < 128123 then 592 else 549
              else if x < 139799 then
                if x < 130681 then 596 else if x < 131430 then 598 else 480
                else if x < 142668 then 486 else if x < 148589 then 561 else 492
          else if x < 236027 then
            if x < 188277 then
              if x < 167494 then
                if x < 158506 then 498 else 573
                else if x < 175719 then 504 else if x < 177643 then 585 else 510
              else if x < 199415 then
                if x < 194397 then 516 else 597
                else if x < 211074 then 522 else if x < 223271 then 528 else 534
            else if x < 308842 then
              if x < 263286 then
                if x < 249358 then 540 else 546
                else if x < 277828 then 552 else if x < 293007 then 558 else 564
              else if x < 360496 then
                if x < 325354 then 570 else if x < 342565 then 576 else 582
                else if x < 379171 then 588 else if x < 398612 then 594 else 600

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem table : ∀ i : Fin 601,
    recover (Finset.lcmInterval i.val 5) = max i.val 300 := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m n hm hmax hgap _ he
  have eq := congrArg recover he
  have hm' := table ⟨m, by omega⟩
  have hn' := table ⟨n, by omega⟩
  dsimp only at hm' hn'
  rw [hm', hn'] at eq
  omega
