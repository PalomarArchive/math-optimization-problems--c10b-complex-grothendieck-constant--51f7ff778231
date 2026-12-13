module

public import ComplexGrothendieckUB.ZeroQuadCert2Data


@[expose] public section

namespace ComplexGrothendieckUB

def zqGridG2_2 : List ℚ :=
  let c0 : List (ℚ) := [
    mkRat 585 256, mkRat 293 128, mkRat 587 256, mkRat 147 64,
    mkRat 589 256, mkRat 295 128, mkRat 591 256, mkRat 37 16,
    mkRat 593 256, mkRat 297 128, mkRat 595 256, mkRat 149 64,
    mkRat 597 256, mkRat 299 128, mkRat 599 256, mkRat 75 32,
    mkRat 601 256, mkRat 301 128, mkRat 603 256, mkRat 151 64,
    mkRat 605 256, mkRat 303 128, mkRat 607 256, mkRat 19 8,
    mkRat 609 256, mkRat 305 128, mkRat 611 256, mkRat 153 64,
    mkRat 613 256, mkRat 307 128, mkRat 615 256, mkRat 77 32,
    mkRat 617 256, mkRat 309 128, mkRat 619 256, mkRat 155 64,
    mkRat 621 256, mkRat 311 128, mkRat 623 256, mkRat 39 16
]
  let c1 : List (ℚ) := [
    mkRat 625 256, mkRat 313 128, mkRat 627 256, mkRat 157 64,
    mkRat 629 256, mkRat 315 128, mkRat 631 256, mkRat 79 32,
    mkRat 633 256, mkRat 317 128, mkRat 635 256, mkRat 159 64,
    mkRat 637 256, mkRat 319 128, mkRat 639 256, mkRat 5 2,
    mkRat 641 256, mkRat 321 128, mkRat 643 256, mkRat 161 64,
    mkRat 1289 512, mkRat 645 256, mkRat 1291 512, mkRat 323 128,
    mkRat 1293 512, mkRat 647 256, mkRat 1295 512, mkRat 81 32,
    mkRat 1297 512, mkRat 649 256, mkRat 1299 512, mkRat 325 128,
    mkRat 1301 512, mkRat 651 256, mkRat 1303 512, mkRat 163 64,
    mkRat 1305 512, mkRat 653 256, mkRat 1307 512, mkRat 327 128
]
  let c2 : List (ℚ) := [
    mkRat 1309 512, mkRat 655 256, mkRat 1311 512, mkRat 41 16,
    mkRat 1313 512, mkRat 657 256, mkRat 1315 512, mkRat 329 128,
    mkRat 659 256, mkRat 165 64, mkRat 661 256, mkRat 331 128,
    mkRat 663 256, mkRat 83 32, mkRat 665 256, mkRat 333 128,
    mkRat 667 256, mkRat 167 64, mkRat 669 256, mkRat 335 128,
    mkRat 671 256, mkRat 21 8, mkRat 673 256, mkRat 337 128,
    mkRat 675 256, mkRat 169 64, mkRat 677 256, mkRat 339 128,
    mkRat 679 256, mkRat 85 32, mkRat 681 256, mkRat 341 128,
    mkRat 683 256, mkRat 171 64, mkRat 685 256, mkRat 343 128,
    mkRat 687 256, mkRat 43 16, mkRat 689 256, mkRat 345 128
]
  let c3 : List (ℚ) := [
    mkRat 691 256, mkRat 173 64, mkRat 693 256, mkRat 347 128,
    mkRat 695 256, mkRat 87 32, mkRat 697 256, mkRat 349 128,
    mkRat 699 256, mkRat 175 64, mkRat 701 256, mkRat 351 128,
    mkRat 703 256, mkRat 11 4, mkRat 705 256, mkRat 353 128,
    mkRat 707 256, mkRat 177 64, mkRat 355 128, mkRat 89 32,
    mkRat 357 128, mkRat 179 64, mkRat 359 128, mkRat 45 16,
    mkRat 361 128, mkRat 181 64, mkRat 363 128, mkRat 91 32,
    mkRat 365 128, mkRat 183 64, mkRat 367 128, mkRat 23 8,
    mkRat 369 128, mkRat 185 64, mkRat 371 128, mkRat 93 32,
    mkRat 373 128, mkRat 187 64, mkRat 375 128, mkRat 47 16
]
  let c4 : List (ℚ) := [
    mkRat 377 128, mkRat 189 64, mkRat 379 128, mkRat 95 32,
    mkRat 381 128, mkRat 191 64, mkRat 383 128, mkRat 3 1,
    mkRat 385 128, mkRat 193 64, mkRat 387 128, mkRat 97 32,
    mkRat 389 128, mkRat 195 64, mkRat 391 128, mkRat 49 16,
    mkRat 393 128, mkRat 197 64, mkRat 395 128, mkRat 99 32,
    mkRat 397 128, mkRat 199 64, mkRat 399 128, mkRat 25 8,
    mkRat 401 128, mkRat 201 64, mkRat 403 128, mkRat 101 32,
    mkRat 809 256, mkRat 405 128, mkRat 811 256, mkRat 203 64,
    mkRat 813 256, mkRat 407 128, mkRat 815 256, mkRat 51 16,
    mkRat 817 256, mkRat 409 128, mkRat 819 256, mkRat 205 64
]
  let c5 : List (ℚ) := [
    mkRat 821 256, mkRat 411 128, mkRat 823 256, mkRat 103 32,
    mkRat 825 256, mkRat 413 128, mkRat 827 256, mkRat 207 64,
    mkRat 829 256, mkRat 415 128, mkRat 831 256, mkRat 13 4,
    mkRat 833 256, mkRat 417 128, mkRat 835 256, mkRat 209 64,
    mkRat 837 256, mkRat 419 128, mkRat 839 256, mkRat 105 32,
    mkRat 841 256, mkRat 421 128, mkRat 843 256, mkRat 211 64,
    mkRat 845 256, mkRat 423 128, mkRat 847 256, mkRat 53 16,
    mkRat 849 256, mkRat 425 128, mkRat 851 256, mkRat 213 64,
    mkRat 853 256, mkRat 427 128, mkRat 855 256, mkRat 107 32,
    mkRat 857 256, mkRat 429 128, mkRat 859 256, mkRat 215 64
]
  let c6 : List (ℚ) := [
    mkRat 861 256, mkRat 431 128, mkRat 27 8, mkRat 433 128,
    mkRat 217 64, mkRat 435 128, mkRat 109 32, mkRat 437 128,
    mkRat 219 64, mkRat 439 128, mkRat 55 16, mkRat 441 128,
    mkRat 221 64, mkRat 443 128, mkRat 111 32, mkRat 445 128,
    mkRat 223 64, mkRat 447 128, mkRat 7 2, mkRat 449 128,
    mkRat 225 64, mkRat 451 128, mkRat 113 32, mkRat 227 64,
    mkRat 57 16, mkRat 229 64, mkRat 115 32, mkRat 231 64,
    mkRat 29 8, mkRat 233 64, mkRat 117 32, mkRat 235 64,
    mkRat 59 16, mkRat 237 64, mkRat 119 32, mkRat 239 64,
    mkRat 15 4, mkRat 241 64, mkRat 121 32, mkRat 243 64
]
  let c7 : List (ℚ) := [
    mkRat 61 16, mkRat 245 64, mkRat 123 32, mkRat 247 64,
    mkRat 31 8, mkRat 249 64, mkRat 125 32, mkRat 251 64,
    mkRat 63 16, mkRat 253 64, mkRat 127 32, mkRat 255 64,
    mkRat 4 1, mkRat 257 64, mkRat 129 32, mkRat 65 16,
    mkRat 131 32, mkRat 33 8, mkRat 133 32, mkRat 67 16,
    mkRat 135 32, mkRat 17 4, mkRat 137 32, mkRat 69 16,
    mkRat 139 32, mkRat 35 8, mkRat 281 64, mkRat 141 32,
    mkRat 283 64, mkRat 71 16, mkRat 285 64, mkRat 143 32,
    mkRat 287 64, mkRat 9 2, mkRat 289 64, mkRat 145 32,
    mkRat 291 64, mkRat 73 16, mkRat 293 64, mkRat 147 32
]
  let c8 : List (ℚ) := [
    mkRat 295 64, mkRat 37 8, mkRat 297 64, mkRat 149 32,
    mkRat 299 64, mkRat 75 16, mkRat 601 128, mkRat 301 64,
    mkRat 603 128, mkRat 151 32, mkRat 605 128, mkRat 303 64,
    mkRat 607 128, mkRat 19 4, mkRat 609 128, mkRat 305 64,
    mkRat 611 128, mkRat 153 32, mkRat 613 128, mkRat 307 64,
    mkRat 615 128, mkRat 77 16, mkRat 617 128, mkRat 309 64,
    mkRat 619 128, mkRat 155 32, mkRat 311 64, mkRat 39 8,
    mkRat 313 64, mkRat 157 32, mkRat 315 64, mkRat 79 16,
    mkRat 317 64, mkRat 159 32, mkRat 319 64, mkRat 5 1,
    mkRat 321 64, mkRat 161 32, mkRat 81 16, mkRat 163 32
]
  let c9 : List (ℚ) := [
    mkRat 41 8, mkRat 165 32, mkRat 83 16, mkRat 167 32,
    mkRat 21 4, mkRat 169 32, mkRat 85 16, mkRat 171 32,
    mkRat 43 8, mkRat 173 32, mkRat 87 16, mkRat 175 32,
    mkRat 11 2, mkRat 177 32, mkRat 89 16, mkRat 179 32,
    mkRat 45 8, mkRat 181 32, mkRat 91 16, mkRat 183 32,
    mkRat 23 4, mkRat 185 32, mkRat 93 16, mkRat 187 32,
    mkRat 47 8, mkRat 189 32, mkRat 95 16, mkRat 381 64,
    mkRat 191 32, mkRat 383 64, mkRat 6 1, mkRat 385 64,
    mkRat 193 32, mkRat 387 64, mkRat 97 16, mkRat 777 128,
    mkRat 389 64, mkRat 779 128, mkRat 195 32, mkRat 1561 256
]
  let c10 : List (ℚ) := [
    mkRat 781 128, mkRat 1563 256, mkRat 391 64, mkRat 1565 256,
    mkRat 783 128, mkRat 1567 256, mkRat 49 8, mkRat 785 128,
    mkRat 393 64, mkRat 787 128, mkRat 197 32, mkRat 395 64,
    mkRat 99 16, mkRat 397 64, mkRat 199 32, mkRat 399 64,
    mkRat 25 4, mkRat 201 32, mkRat 101 16, mkRat 203 32,
    mkRat 51 8, mkRat 205 32, mkRat 103 16, mkRat 207 32,
    mkRat 13 2, mkRat 209 32, mkRat 105 16, mkRat 53 8,
    mkRat 107 16, mkRat 27 4, mkRat 109 16, mkRat 55 8,
    mkRat 111 16, mkRat 7 1, mkRat 113 16, mkRat 57 8,
    mkRat 115 16, mkRat 29 4, mkRat 117 16, mkRat 59 8
]
  let c11 : List (ℚ) := [
    mkRat 119 16, mkRat 15 2, mkRat 121 16, mkRat 243 32,
    mkRat 61 8, mkRat 245 32, mkRat 123 16, mkRat 247 32,
    mkRat 31 4, mkRat 497 64, mkRat 249 32, mkRat 499 64,
    mkRat 999 128, mkRat 125 16, mkRat 1001 128, mkRat 501 64,
    mkRat 1003 128, mkRat 251 32, mkRat 503 64, mkRat 63 8,
    mkRat 253 32, mkRat 127 16, mkRat 255 32, mkRat 8 1,
    mkRat 129 16, mkRat 65 8, mkRat 131 16, mkRat 33 4,
    mkRat 133 16, mkRat 67 8, mkRat 17 2, mkRat 69 8,
    mkRat 35 4, mkRat 71 8, mkRat 9 1, mkRat 73 8,
    mkRat 37 4, mkRat 75 8, mkRat 19 2, mkRat 77 8
]
  let c12 : List (ℚ) := [
    mkRat 39 4, mkRat 79 8, mkRat 10 1, mkRat 81 8,
    mkRat 41 4, mkRat 165 16, mkRat 83 8, mkRat 167 16,
    mkRat 21 2, mkRat 169 16, mkRat 85 8, mkRat 341 32,
    mkRat 171 16, mkRat 343 32, mkRat 43 4, mkRat 173 16,
    mkRat 87 8, mkRat 175 16, mkRat 11 1, mkRat 89 8,
    mkRat 45 4, mkRat 91 8, mkRat 23 2, mkRat 47 4,
    mkRat 12 1, mkRat 49 4, mkRat 25 2, mkRat 51 4,
    mkRat 13 1, mkRat 27 2, mkRat 14 1, mkRat 29 2,
    mkRat 15 1, mkRat 16 1, mkRat 17 1, mkRat 18 1,
    mkRat 20 1, mkRat 24 1
]
  c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12

theorem zqGridG2_2_ok :
    checkDyZqChordGridRange zqCgReDy2 zqCgImDy2 zqSplitG2 24 zqGridG2_2 = true := by
  decide +kernel

end ComplexGrothendieckUB
