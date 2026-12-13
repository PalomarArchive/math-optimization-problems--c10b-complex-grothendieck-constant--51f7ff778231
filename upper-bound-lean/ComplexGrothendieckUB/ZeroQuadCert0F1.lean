module

public import ComplexGrothendieckUB.ZeroQuadCert0Data


@[expose] public section

namespace ComplexGrothendieckUB

def zqGridF1_0 : List ℚ :=
  let c0 : List (ℚ) := [
    mkRat 1 128, mkRat 1 64, mkRat 1 32, mkRat 3 64,
    mkRat 1 16, mkRat 9 128, mkRat 5 64, mkRat 11 128,
    mkRat 3 32, mkRat 13 128, mkRat 7 64, mkRat 29 256,
    mkRat 15 128, mkRat 31 256, mkRat 1 8, mkRat 33 256,
    mkRat 17 128, mkRat 35 256, mkRat 9 64, mkRat 37 256,
    mkRat 19 128, mkRat 5 32, mkRat 21 128, mkRat 11 64,
    mkRat 23 128, mkRat 3 16, mkRat 25 128, mkRat 13 64,
    mkRat 27 128, mkRat 7 32, mkRat 15 64, mkRat 1 4,
    mkRat 17 64, mkRat 35 128, mkRat 9 32, mkRat 37 128,
    mkRat 19 64, mkRat 39 128, mkRat 5 16, mkRat 41 128
]
  let c1 : List (ℚ) := [
    mkRat 21 64, mkRat 43 128, mkRat 11 32, mkRat 45 128,
    mkRat 23 64, mkRat 93 256, mkRat 47 128, mkRat 95 256,
    mkRat 3 8, mkRat 97 256, mkRat 49 128, mkRat 99 256,
    mkRat 25 64, mkRat 101 256, mkRat 51 128, mkRat 103 256,
    mkRat 13 32, mkRat 105 256, mkRat 53 128, mkRat 107 256,
    mkRat 27 64, mkRat 109 256, mkRat 55 128, mkRat 111 256,
    mkRat 7 16, mkRat 57 128, mkRat 29 64, mkRat 59 128,
    mkRat 15 32, mkRat 61 128, mkRat 31 64, mkRat 63 128,
    mkRat 1 2, mkRat 65 128, mkRat 33 64, mkRat 67 128,
    mkRat 17 32, mkRat 69 128, mkRat 35 64, mkRat 71 128
]
  let c2 : List (ℚ) := [
    mkRat 9 16, mkRat 73 128, mkRat 37 64, mkRat 149 256,
    mkRat 75 128, mkRat 151 256, mkRat 19 32, mkRat 153 256,
    mkRat 77 128, mkRat 155 256, mkRat 39 64, mkRat 157 256,
    mkRat 79 128, mkRat 159 256, mkRat 5 8, mkRat 161 256,
    mkRat 81 128, mkRat 163 256, mkRat 41 64, mkRat 165 256,
    mkRat 83 128, mkRat 167 256, mkRat 21 32, mkRat 169 256,
    mkRat 85 128, mkRat 171 256, mkRat 43 64, mkRat 173 256,
    mkRat 87 128, mkRat 175 256, mkRat 11 16, mkRat 177 256,
    mkRat 89 128, mkRat 179 256, mkRat 45 64, mkRat 181 256,
    mkRat 91 128, mkRat 183 256, mkRat 23 32, mkRat 185 256
]
  let c3 : List (ℚ) := [
    mkRat 93 128, mkRat 187 256, mkRat 47 64, mkRat 189 256,
    mkRat 95 128, mkRat 191 256, mkRat 3 4, mkRat 193 256,
    mkRat 97 128, mkRat 195 256, mkRat 49 64, mkRat 197 256,
    mkRat 99 128, mkRat 199 256, mkRat 25 32, mkRat 101 128,
    mkRat 51 64, mkRat 103 128, mkRat 13 16, mkRat 105 128,
    mkRat 53 64, mkRat 107 128, mkRat 27 32, mkRat 109 128,
    mkRat 55 64, mkRat 111 128, mkRat 223 256, mkRat 7 8,
    mkRat 225 256, mkRat 113 128, mkRat 227 256, mkRat 57 64,
    mkRat 229 256, mkRat 115 128, mkRat 231 256, mkRat 29 32,
    mkRat 233 256, mkRat 117 128, mkRat 235 256, mkRat 59 64
]
  let c4 : List (ℚ) := [
    mkRat 237 256, mkRat 119 128, mkRat 239 256, mkRat 15 16,
    mkRat 241 256, mkRat 121 128, mkRat 243 256, mkRat 61 64,
    mkRat 245 256, mkRat 123 128, mkRat 247 256, mkRat 31 32,
    mkRat 249 256, mkRat 125 128, mkRat 251 256, mkRat 63 64,
    mkRat 253 256, mkRat 127 128, mkRat 255 256, mkRat 1 1,
    mkRat 257 256, mkRat 129 128, mkRat 259 256, mkRat 65 64,
    mkRat 261 256, mkRat 131 128, mkRat 263 256, mkRat 33 32,
    mkRat 265 256, mkRat 133 128, mkRat 267 256, mkRat 67 64,
    mkRat 269 256, mkRat 135 128, mkRat 271 256, mkRat 17 16,
    mkRat 273 256, mkRat 137 128, mkRat 275 256, mkRat 69 64
]
  let c5 : List (ℚ) := [
    mkRat 277 256, mkRat 139 128, mkRat 279 256, mkRat 35 32,
    mkRat 281 256, mkRat 141 128, mkRat 283 256, mkRat 71 64,
    mkRat 285 256, mkRat 143 128, mkRat 287 256, mkRat 9 8,
    mkRat 289 256, mkRat 145 128, mkRat 291 256, mkRat 73 64,
    mkRat 293 256, mkRat 147 128, mkRat 295 256, mkRat 37 32,
    mkRat 297 256, mkRat 149 128, mkRat 299 256, mkRat 75 64,
    mkRat 301 256, mkRat 151 128, mkRat 303 256, mkRat 19 16,
    mkRat 305 256, mkRat 153 128, mkRat 307 256, mkRat 77 64,
    mkRat 309 256, mkRat 155 128, mkRat 311 256, mkRat 39 32,
    mkRat 313 256, mkRat 157 128, mkRat 315 256, mkRat 79 64
]
  let c6 : List (ℚ) := [
    mkRat 317 256, mkRat 159 128, mkRat 319 256, mkRat 5 4,
    mkRat 321 256, mkRat 161 128, mkRat 323 256, mkRat 81 64,
    mkRat 325 256, mkRat 163 128, mkRat 327 256, mkRat 41 32,
    mkRat 329 256, mkRat 165 128, mkRat 331 256, mkRat 83 64,
    mkRat 333 256, mkRat 167 128, mkRat 335 256, mkRat 21 16,
    mkRat 337 256, mkRat 169 128, mkRat 339 256, mkRat 85 64,
    mkRat 341 256, mkRat 171 128, mkRat 343 256, mkRat 43 32,
    mkRat 345 256, mkRat 173 128, mkRat 347 256, mkRat 87 64,
    mkRat 349 256, mkRat 175 128, mkRat 351 256, mkRat 11 8,
    mkRat 353 256, mkRat 177 128, mkRat 355 256, mkRat 89 64
]
  let c7 : List (ℚ) := [
    mkRat 357 256, mkRat 179 128, mkRat 359 256, mkRat 45 32,
    mkRat 361 256, mkRat 181 128, mkRat 363 256, mkRat 91 64,
    mkRat 365 256, mkRat 183 128, mkRat 367 256, mkRat 23 16,
    mkRat 369 256, mkRat 185 128, mkRat 371 256, mkRat 93 64,
    mkRat 373 256, mkRat 187 128, mkRat 375 256, mkRat 47 32,
    mkRat 377 256, mkRat 189 128, mkRat 379 256, mkRat 95 64,
    mkRat 381 256, mkRat 191 128, mkRat 383 256, mkRat 3 2,
    mkRat 385 256, mkRat 193 128, mkRat 387 256, mkRat 97 64,
    mkRat 389 256, mkRat 195 128, mkRat 391 256, mkRat 49 32,
    mkRat 393 256, mkRat 197 128, mkRat 395 256, mkRat 99 64
]
  let c8 : List (ℚ) := [
    mkRat 397 256, mkRat 199 128, mkRat 399 256, mkRat 25 16,
    mkRat 401 256, mkRat 201 128, mkRat 403 256, mkRat 101 64,
    mkRat 405 256, mkRat 203 128, mkRat 407 256, mkRat 51 32,
    mkRat 409 256, mkRat 205 128, mkRat 411 256, mkRat 103 64,
    mkRat 413 256, mkRat 207 128, mkRat 415 256, mkRat 13 8,
    mkRat 417 256, mkRat 209 128, mkRat 419 256, mkRat 105 64,
    mkRat 421 256, mkRat 211 128, mkRat 423 256, mkRat 53 32,
    mkRat 425 256, mkRat 213 128, mkRat 427 256, mkRat 107 64,
    mkRat 429 256, mkRat 215 128, mkRat 431 256, mkRat 27 16,
    mkRat 433 256, mkRat 217 128, mkRat 435 256, mkRat 109 64
]
  let c9 : List (ℚ) := [
    mkRat 437 256, mkRat 219 128, mkRat 439 256, mkRat 55 32,
    mkRat 441 256, mkRat 221 128, mkRat 443 256, mkRat 111 64,
    mkRat 445 256, mkRat 223 128, mkRat 447 256, mkRat 7 4,
    mkRat 449 256, mkRat 225 128, mkRat 451 256, mkRat 113 64,
    mkRat 453 256, mkRat 227 128, mkRat 455 256, mkRat 57 32,
    mkRat 457 256, mkRat 229 128, mkRat 459 256, mkRat 115 64,
    mkRat 461 256, mkRat 231 128, mkRat 463 256, mkRat 29 16,
    mkRat 465 256, mkRat 233 128, mkRat 467 256, mkRat 117 64,
    mkRat 469 256, mkRat 235 128, mkRat 471 256, mkRat 59 32,
    mkRat 473 256, mkRat 237 128, mkRat 475 256, mkRat 119 64
]
  let c10 : List (ℚ) := [
    mkRat 477 256, mkRat 239 128, mkRat 479 256, mkRat 15 8,
    mkRat 481 256, mkRat 241 128, mkRat 483 256, mkRat 121 64,
    mkRat 485 256, mkRat 243 128, mkRat 487 256, mkRat 61 32,
    mkRat 489 256, mkRat 245 128, mkRat 491 256, mkRat 123 64,
    mkRat 493 256, mkRat 247 128, mkRat 495 256, mkRat 31 16,
    mkRat 497 256, mkRat 249 128, mkRat 499 256, mkRat 125 64,
    mkRat 501 256, mkRat 251 128, mkRat 503 256, mkRat 63 32,
    mkRat 505 256, mkRat 253 128, mkRat 507 256, mkRat 127 64,
    mkRat 509 256, mkRat 255 128, mkRat 511 256, mkRat 2 1,
    mkRat 513 256, mkRat 257 128, mkRat 515 256, mkRat 129 64
]
  let c11 : List (ℚ) := [
    mkRat 517 256, mkRat 259 128, mkRat 519 256, mkRat 65 32,
    mkRat 521 256, mkRat 261 128, mkRat 523 256, mkRat 131 64,
    mkRat 525 256, mkRat 263 128, mkRat 527 256, mkRat 33 16,
    mkRat 529 256, mkRat 265 128, mkRat 531 256, mkRat 133 64,
    mkRat 533 256, mkRat 267 128, mkRat 535 256, mkRat 67 32,
    mkRat 537 256, mkRat 269 128, mkRat 539 256, mkRat 135 64,
    mkRat 541 256, mkRat 271 128, mkRat 543 256, mkRat 17 8,
    mkRat 545 256, mkRat 273 128, mkRat 547 256, mkRat 137 64,
    mkRat 549 256, mkRat 275 128, mkRat 551 256, mkRat 69 32,
    mkRat 553 256, mkRat 277 128, mkRat 555 256, mkRat 139 64
]
  let c12 : List (ℚ) := [
    mkRat 557 256, mkRat 279 128, mkRat 559 256, mkRat 35 16,
    mkRat 561 256, mkRat 281 128, mkRat 563 256, mkRat 141 64,
    mkRat 565 256, mkRat 283 128, mkRat 567 256, mkRat 71 32,
    mkRat 569 256, mkRat 285 128, mkRat 571 256, mkRat 143 64,
    mkRat 573 256, mkRat 287 128, mkRat 575 256, mkRat 9 4,
    mkRat 577 256, mkRat 289 128, mkRat 579 256, mkRat 145 64,
    mkRat 581 256, mkRat 291 128, mkRat 583 256, mkRat 73 32,
    mkRat 585 256, mkRat 293 128, mkRat 587 256, mkRat 147 64,
    mkRat 589 256, mkRat 295 128, mkRat 591 256, mkRat 37 16,
    mkRat 593 256, mkRat 297 128, mkRat 595 256
]
  c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12

theorem zqGridF1_0_ok :
    checkDyZqChordGridRange zqCfReDy0 zqCfImDy0 0 zqSplitF0 zqGridF1_0 = true := by
  decide +kernel

end ComplexGrothendieckUB
