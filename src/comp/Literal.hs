module Literal(Literal(..)) where
import IntLit
import PPrint
import PVPrint
import Eval(NFData(..))

data Literal
        = LString String
        | LChar Char
        | LInt IntLit
        | LReal Double
        | LPosition -- a position literal is a placeholder for the position in CLiteral
        deriving (Eq, Ord, Show)


instance PPrint Literal where
    pPrint _ _ (LString s) = text (show s)
    pPrint _ _ (LChar c) = text (show c)
    pPrint d p (LInt i) = pPrint d p i
    pPrint _ _ (LReal r) = text (showRealLit r)
    pPrint _ _ LPosition = text ("<Position>")

instance PVPrint Literal where
    pvPrint _ _ (LString s) = text (show s)
    pvPrint _ _ (LChar c) = text (show [c])
    pvPrint d p (LInt i) = pvPrint d p i
    pvPrint _ _ (LReal r) = text (showRealLit r)
    pvPrint _ _ LPosition = text ("<Position>")

-- The text of a real literal.  For an infinite value "show" gives
-- "Infinity", which both parsers read as a constructor, so such a value is
-- written as a decimal literal that overflows: both parsers read that as
-- the infinite value.
showRealLit :: Double -> String
showRealLit r
    | isInfinite r = if r > 0 then "1.0e309" else "-1.0e309"
    | otherwise = show r

instance NFData Literal where
    rnf (LString s) = rnf s
    rnf (LChar c) = rnf c
    rnf (LInt i) = rnf i
    rnf (LReal r) = rnf r
    rnf LPosition = ()
