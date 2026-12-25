module Main (main) where

import Control.Exception (ErrorCall, displayException, evaluate, try)
import Data.Bits (finiteBitSize)
import Policy

observe :: Points a => Policy a -> IO ()
observe policy = do
  result <- try (evaluate (decide policy)) :: IO (Either ErrorCall Bool)
  case result of
    Right True -> putStrLn "allow"
    Right False -> putStrLn "deny"
    Left err
      | takeWhile (/= '\n') (displayException err) == "forced157" -> putStrLn "bottom"
      | otherwise -> ioError (userError (displayException err))

trees :: Num a => [Policy a]
trees =
  let bad = error "forced157"
      atoms = bad : Score bad : map (Score . fromInteger)
        [negate (2 ^ (63 :: Int)), -1, 0, 8, 9, 10, 2 ^ (63 :: Int) - 2,
         2 ^ (63 :: Int) - 1, 2 ^ (63 :: Int), 2 ^ (100 :: Int)]
  in concat [ [EitherOf a b, Branch True a b, Branch False a b,
               EitherOf (Branch False bad a) (EitherOf b bad)]
            | a <- atoms, b <- atoms ]

main :: IO ()
main = do
  if finiteBitSize (0 :: Int) /= 64 then fail "64-bit Int required" else pure ()
  mapM_ observe (trees :: [Policy Int])
  mapM_ observe (trees :: [Policy Integer])
