# FoldList proofs

This is a proof of equivalence between two solutions to the same problem. The code is found in [FoldList.lean](SQML/FoldList.lean)

## The problem:
You have a piece of paper, let's say you're looking at it from the side, and it's vertical, so it just looks like a thin vertical line. You fold that piece of paper in half to the right (a clockwise fold). Now you have a vertical line which is half the height but has the first half going "up", then a right-hand fold, then the second half going "down". You perform this fold `n` times. Now, if you follow that piece of paper from the start to the end, what folds will you encounter? The answer should be a list of `Left` or `Right` folds.

## Solution 1
This solution is what I came up with first - it comes from the observation that each successive "pattern" of folds contains the same pattern as in the previous iteration, then its "mirror" afterwards. That "mirror" is in reverse, and the folds are inverted.

```
def foldList : Nat -> List Fold
| 0 => []
| n+1 => foldList n ++ [Fold.Right] ++ .reverse (.flip <$> foldList n)
```

## Solution 2
This solution is probably a more direct implementation of the folding process. The idea is that at each stage, we have a piece of paper that is folded back and forth, back and forth, always alternating between going up and going down. The number of straight pieces of paper is `2^n`, where `n` is the number of folds performed so far. Performing another `Right` fold on this stacked arrangement would add a `Right` fold in the middle of each straight piece of paper that is travelling "up", and a `Left` fold in each piece of paper that is travelling "down". Therefore, adding alternating `Right` and `Left` folds throughout (and around) the existing set of folds will simulate the addition of all these extra folds.

```
def foldList' : Nat -> List Fold
| 0 => []
| n+1 => interleave
    (alternate .Right .Left (2^n))
    (foldList' n)
```

## The proof
The proof was very satisfying and interesting to solve, especially given that one solution is singly recursive while the other is doubly recursive. It involved reasoning about the lengths of these iterations, as well as some interesting properties coming out of `alternate` and `interleave` and their interactions when being reversed, flipped, and with `take` and `drop`. `interleave` could probably have been defined using some kind of `flatzip`, which might have saved some time writing lemmas about `interleave`, but this way worked out. The use of two-step induction was also necessary.

The final proof is at the end of the file with the following signature:
```
theorem foldList_eq_foldList' :
    foldList' = foldList
```

I would encourage anybody to prove this theorem themselves if they are interested. It is achievable but non-trivial.