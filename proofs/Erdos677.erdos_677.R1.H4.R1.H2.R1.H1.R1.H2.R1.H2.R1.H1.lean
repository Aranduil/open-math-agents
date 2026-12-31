import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156452
-- Adapted from the length-five certificate.
-- Source: https://lefttosolve.com/r/156451
-- Source: https://lefttosolve.com/r/176553
-- The high digits alone distinguish the starts above 300. The kernel
-- verifies the decoder on all 601 inputs, including the combined lower range.
set_option maxHeartbeats 3000000 in
private def recover (value : ℕ) : ℕ :=
  let x := value / 10000000000
  if x < 30004 then
    if x < 8375 then
      if x < 4105 then
        if x < 2411 then
          if x < 1552 then
            if x < 1231 then
              if x < 857 then
                if x < 853 then 300 else 314
                else if x < 937 then 300 else if x < 941 then 319 else 300
              else if x < 1345 then
                if x < 1243 then 334 else 300
                else if x < 1408 then 339 else if x < 1421 then 304 else 300
            else if x < 1943 then
              if x < 1739 then
                if x < 1572 then 309 else 300
                else if x < 1743 then 354 else if x < 1890 then 300 else 359
              else if x < 2073 then
                if x < 2056 then 300 else 324
                else if x < 2251 then 300 else if x < 2256 then 329 else 300
          else if x < 3454 then
            if x < 2947 then
              if x < 2609 then
                if x < 2452 then 374 else 300
                else if x < 2663 then 379 else if x < 2934 then 300 else 344
              else if x < 3287 then
                if x < 3197 then 300 else 349
                else if x < 3337 then 394 else if x < 3387 then 300 else 302
            else if x < 3733 then
              if x < 3643 then
                if x < 3543 then 303 else 399
                else if x < 3661 then 300 else if x < 3723 then 306 else 300
              else if x < 3972 then
                if x < 3955 then 307 else 310
                else if x < 4031 then 300 else if x < 4058 then 311 else 300
        else if x < 6013 then
          if x < 5047 then
            if x < 4452 then
              if x < 4349 then
                if x < 4326 then 364 else 300
                else if x < 4413 then 315 else if x < 4418 then 414 else 300
              else if x < 4739 then
                if x < 4600 then 369 else 318
                else if x < 4804 then 419 else if x < 4955 then 300 else 322
            else if x < 5642 then
              if x < 5331 then
                if x < 5112 then 323 else 300
                else if x < 5429 then 326 else if x < 5547 then 327 else 300
              else if x < 5732 then
                if x < 5661 then 384 else 300
                else if x < 5836 then 330 else if x < 5843 then 331 else 434
          else if x < 7210 then
            if x < 6512 then
              if x < 6135 then
                if x < 6093 then 300 else 389
                else if x < 6255 then 300 else if x < 6267 then 439 else 335
              else if x < 6642 then
                if x < 6608 then 300 else 338
                else if x < 7086 then 301 else if x < 7183 then 342 else 305
            else if x < 7724 then
              if x < 7612 then
                if x < 7593 then 343 else 346
                else if x < 7631 then 308 else if x < 7640 then 404 else 454
              else if x < 8210 then
                if x < 8130 then 347 else if x < 8155 then 350 else 459
                else if x < 8218 then 409 else if x < 8269 then 312 else 351
      else if x < 16820 then
        if x < 12097 then
          if x < 10172 then
            if x < 9550 then
              if x < 8863 then
                if x < 8844 then 313 else 355
                else if x < 9031 then 316 else if x < 9298 then 317 else 358
              else if x < 9877 then
                if x < 9729 then 320 else 321
                else if x < 9933 then 474 else if x < 10097 then 362 else 363
            else if x < 10907 then
              if x < 10514 then
                if x < 10471 then 424 else 325
                else if x < 10603 then 479 else if x < 10776 then 366 else 367
              else if x < 11311 then
                if x < 11058 then 429 else 328
                else if x < 11494 then 370 else if x < 11883 then 371 else 332
          else if x < 13888 then
            if x < 12986 then
              if x < 12634 then
                if x < 12250 then 333 else 375
                else if x < 12759 then 494 else if x < 12844 then 336 else 378
              else if x < 13415 then
                if x < 13384 then 337 else 444
                else if x < 13674 then 499 else if x < 13688 then 382 else 340
            else if x < 14928 then
              if x < 14306 then
                if x < 13929 then 383 else 341
                else if x < 14548 then 449 else if x < 14773 then 386 else 387
              else if x < 15715 then
                if x < 15467 then 345 else if x < 15705 then 390 else 391
                else if x < 16005 then 348 else if x < 16685 then 514 else 395
        else if x < 22370 then
          if x < 19222 then
            if x < 17987 then
              if x < 17105 then
                if x < 16955 then 352 else 519
                else if x < 17398 then 353 else if x < 17453 then 464 else 398
              else if x < 18522 then
                if x < 18290 then 356 else 357
                else if x < 18545 then 402 else if x < 18798 then 469 else 403
            else if x < 20826 then
              if x < 19646 then
                if x < 19542 then 360 else 361
                else if x < 19936 then 406 else if x < 20094 then 407 else 534
              else if x < 21130 then
                if x < 20864 then 410 else 365
                else if x < 21242 then 411 else if x < 21905 then 539 else 368
          else if x < 25288 then
            if x < 23783 then
              if x < 23358 then
                if x < 22384 then 484 else 415
                else if x < 23364 then 372 else if x < 23734 then 418 else 373
              else if x < 24892 then
                if x < 24726 then 489 else 422
                else if x < 25019 then 376 else if x < 25077 then 554 else 423
            else if x < 26925 then
              if x < 26396 then
                if x < 26154 then 377 else 426
                else if x < 26508 then 559 else if x < 26522 then 380 else 427
              else if x < 28474 then
                if x < 27650 then 381 else if x < 28035 then 430 else 431
                else if x < 28650 then 504 else if x < 29620 then 385 else 435
    else if x < 92872 then
      if x < 51921 then
        if x < 38708 then
          if x < 34367 then
            if x < 32378 then
              if x < 30856 then
                if x < 30199 then 388 else 509
                else if x < 30911 then 438 else if x < 31891 then 574 else 392
              else if x < 32572 then
                if x < 32552 then 393 else 579
                else if x < 33014 then 442 else if x < 33876 then 443 else 396
            else if x < 36243 then
              if x < 34828 then
                if x < 34388 then 446 else 397
                else if x < 35906 then 447 else if x < 35963 then 524 else 400
              else if x < 36726 then
                if x < 36501 then 450 else 401
                else if x < 37917 then 451 else if x < 37997 then 594 else 529
          else if x < 44889 then
            if x < 42392 then
              if x < 39861 then
                if x < 38721 then 455 else 405
                else if x < 40253 then 599 else if x < 40459 then 458 else 408
              else if x < 42941 then
                if x < 42876 then 462 else 412
                else if x < 43499 then 463 else if x < 44625 then 413 else 466
            else if x < 47405 then
              if x < 45413 then
                if x < 45199 then 544 else 467
                else if x < 46067 then 416 else if x < 46956 then 417 else 470
              else if x < 48760 then
                if x < 47554 then 549 else if x < 48074 then 471 else 420
                else if x < 50010 then 421 else if x < 51582 then 475 else 425
        else if x < 69518 then
          if x < 60055 then
            if x < 56849 then
              if x < 54564 then
                if x < 53787 then 478 else 428
                else if x < 55242 then 482 else if x < 55671 then 483 else 564
              else if x < 57637 then
                if x < 57317 then 432 else 486
                else if x < 58023 then 433 else if x < 58679 then 487 else 569
            else if x < 63938 then
              if x < 60880 then
                if x < 60186 then 436 else 490
                else if x < 60921 then 437 else if x < 63410 then 491 else 440
              else if x < 66282 then
                if x < 64273 then 495 else 441
                else if x < 67822 then 498 else if x < 68530 then 445 else 584
          else if x < 78435 then
            if x < 73747 then
              if x < 70590 then
                if x < 70347 then 502 else 503
                else if x < 72105 then 448 else if x < 72885 then 589 else 506
              else if x < 75412 then
                if x < 74427 then 507 else 452
                else if x < 76386 then 453 else if x < 77283 then 510 else 511
            else if x < 83810 then
              if x < 80959 then
                if x < 79465 then 456 else 457
                else if x < 82622 then 515 else if x < 83698 then 460 else 461
              else if x < 88749 then
                if x < 87742 then 518 else if x < 88116 then 522 else 465
                else if x < 91557 then 523 else if x < 91827 then 468 else 526
      else if x < 167856 then
        if x < 124829 then
          if x < 107786 then
            if x < 101282 then
              if x < 96317 then
                if x < 96068 then 527 else 530
                else if x < 97154 then 472 else if x < 97539 then 531 else 473
              else if x < 102556 then
                if x < 101599 then 476 else 535
                else if x < 105042 then 477 else if x < 106458 then 538 else 480
            else if x < 115963 then
              if x < 110998 then
                if x < 109785 then 481 else 542
                else if x < 113237 then 543 else if x < 114705 then 485 else 546
              else if x < 119806 then
                if x < 117474 then 547 else 488
                else if x < 121111 then 550 else if x < 123329 then 551 else 492
          else if x < 143651 then
            if x < 135768 then
              if x < 129424 then
                if x < 126449 then 493 else 555
                else if x < 130579 then 496 else if x < 130986 then 558 else 497
              else if x < 137394 then
                if x < 136261 then 500 else 562
                else if x < 137713 then 501 else if x < 142147 then 563 else 566
            else if x < 156169 then
              if x < 148244 then
                if x < 144062 then 567 else 505
                else if x < 149237 then 570 else if x < 149801 then 508 else 571
              else if x < 161092 then
                if x < 156378 then 575 else if x < 158207 then 512 else 513
                else if x < 163801 then 578 else if x < 165702 then 516 else 517
        else if x < 244856 then
          if x < 191497 then
            if x < 176643 then
              if x < 171516 then
                if x < 169584 then 582 else 583
                else if x < 173491 then 520 else if x < 174856 then 521 else 586
              else if x < 182096 then
                if x < 181582 then 587 else 525
                else if x < 183945 then 590 else if x < 187855 then 591 else 528
            else if x < 207768 then
              if x < 197329 then
                if x < 196499 then 595 else 532
                else if x < 198711 then 598 else if x < 205472 then 533 else 536
              else if x < 217166 then
                if x < 214784 then 537 else 540
                else if x < 226916 then 541 else if x < 234465 then 545 else 548
          else if x < 315593 then
            if x < 269643 then
              if x < 255627 then
                if x < 247512 then 552 else 553
                else if x < 258380 then 556 else if x < 266790 then 557 else 560
              else if x < 290338 then
                if x < 281313 then 561 else 565
                else if x < 302746 then 568 else if x < 305916 then 572 else 573
            else if x < 356891 then
              if x < 328891 then
                if x < 318875 then 576 else 577
                else if x < 332288 then 580 else if x < 346167 then 581 else 585
              else if x < 386850 then
                if x < 371619 then 588 else if x < 375379 then 592 else 593
                else if x < 390738 then 596 else if x < 402598 then 597 else 600

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem table : ∀ i : Fin 601,
    recover (Finset.lcmInterval i.val 6) = max i.val 300 := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m n hm hmax hgap _ he
  have eq := congrArg recover he
  have hm' := table ⟨m, by omega⟩
  have hn' := table ⟨n, by omega⟩
  dsimp only at hm' hn'
  rw [hm', hn'] at eq
  omega
