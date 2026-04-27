-- The sole purpose of this module is to have our produced
-- executable named 'levenshtein'; it simply re-exports
-- 05-Main's main.

{-# OPTIONS --guardedness #-}

module levenshtein where

import 05-Main

main = 05-Main.main
