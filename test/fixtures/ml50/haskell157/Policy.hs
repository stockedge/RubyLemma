module Policy (Policy(..), Points(..), decide) where

data Policy a = Score a | EitherOf (Policy a) (Policy a)
              | Branch Bool (Policy a) (Policy a)

class Points a where
  qualifies :: a -> Bool

instance Points Int where
  qualifies x = x + 1 >= 10

instance Points Integer where
  qualifies x = x + 1 >= 10

decide :: Points a => Policy a -> Bool
decide (Score x) = qualifies x
decide (EitherOf a b) = decide a || decide b
decide (Branch p a b) = if p then decide a else decide b
