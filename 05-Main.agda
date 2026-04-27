------------------------------------------------------------------------
-- Building a small executable
--
-- This is a skeleton giving you the most basic executable using the
-- Levenshtein distance you could think of: ask for two strings and
-- print their distance.
------------------------------------------------------------------------


{-# OPTIONS --guardedness #-}

module 05-Main where

open import 01-Data
open import 02-Edit
open import 03-Dist
open import 04-Calc

open import Data.Product.Base using (_,_; _×_)
open import Data.String.Base using (String; _++_; unwords; fromChar)
open import Function.Base using (_$_)
open import Data.Unit.Polymorphic.Base using (⊤)
open import IO using (Main; IO; run; putStrLn; putStr; getLine; _>>=_; _>>_)

import Data.Nat.Show as ℕₛ

ansi : String → String → String
ansi code s = "\ESC[" ++ code ++ "m" ++ s ++ "\ESC[0m"

red    : String → String
red    = ansi "91"

green  : String → String
green  = ansi "92"

yellow : String → String
yellow = ansi "93"

showEditH : {A : Set a} → (A → String) → {xs ys : [> A ]} → (spl : Split xs) → (spr : Split ys) → Edit spl spr k
         → [> String ] × [> String ] × [> String ]
showEditH _    _                _                 done     = [>] , [>] , [>]
showEditH show (sx || x :> xs) spr               (delL e) =
  let (t , m , b) = showEditH show (sx <: x || xs) spr e
  in red (show x) :> t , red "-" :> m , " " :> b
showEditH show spl              (sy || y :> ys)  (delR e) =
  let (t , m , b) = showEditH show spl (sy <: y || ys) e
  in " " :> t , green "+" :> m , green (show y) :> b
showEditH show (sx || x :> xs) (sy || .x :> ys) (same e) =
  let (t , m , b) = showEditH show (sx <: x || xs) (sy <: x || ys) e
  in (show x) :> t , "|" :> m , (show x) :> b
showEditH show (sx || x :> xs) (sy || y :> ys)  (swap e) =
  let (t , m , b) = showEditH show (sx <: x || xs) (sy <: y || ys) e
  in yellow (show x) :> t , yellow "~" :> m , yellow (show y) :> b

showList : {A : Set a} → (A → String) → [> A ] → String
showList _    [>]       = ""
showList show (x :> xs) = show x ++ showList show xs

splitRight : {A : Set a} → {xs : [> A ]} → Split xs → [> A ]
splitRight (_ || ys) = ys

promptString : IO String
promptString = do
  putStrLn "Please provide a string: "
  getLine

main : Main
main = run $ do
  start ← promptString
  end ← promptString
  let (n , mkEdit e) = levenshtein start end
  putStrLn $ yellow "Yellow ~ is a swap"
  putStrLn $ red "Red - is a deletion"
  putStrLn $ green "Green + is an insertion"
  putStrLn $ "White is stay the same"
  putStrLn $ "Distance: " ++ ℕₛ.show n
  let (t , m , b) = showEditH fromChar _ _ e
  putStrLn (unwords t)
  putStrLn (unwords m)
  putStrLn (unwords b)
