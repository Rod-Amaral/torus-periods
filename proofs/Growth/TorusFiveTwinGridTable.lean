import TorusFiveSquareTone
namespace Torus.Weave
open Torus.Sixteen Finset

/-! Check a parity section of size m after dividing height differences by two. -/

def lim (m:ℕ) := (m-3)/2
def loose (k:ℕ) (u:Side) (n:ℕ) := u.thin && decide (u.num+2*n+4≤k)
def quiet (u:Side) (n:ℕ) := !u.has || decide (n=0)
def ask (m n:ℕ) (u v w:Side) (a b c d:ℕ) : Demand :=
  if a=0 then ⟨true,false,false,false⟩ else
  let k:=lim m
  let space:=decide (u.num+2*b≤k ∧ v.num+2*c≤8 ∧ w.num+2*d≤8)
  if a=1 ∨ (m+n+2*a≤16+k ∧ (vacant v c ∨ vacant w d)) then
    ⟨space,false,false,false⟩
  else
    let x:=loose k u b && quiet v c && quiet w d
    let y:=loose 8 v c && quiet u b && quiet w d
    let z:=loose 8 w d && quiet u b && quiet v c
    ⟨space && (if 3≤a then x && y && z else x || y || z),
      x && !y && !z, y && !x && !z, z && !x && !y⟩

def good (m:ℕ) (A:Row) (u v w:Side) : Bool :=
  net u v w (ask m A.num u v w A.o A.p A.q A.r) (ask m A.num u v w A.p A.o A.r A.q)
    (ask m A.num u v w A.q A.r A.o A.p) (ask m A.num u v w A.r A.q A.p A.o)

def inside (m:ℕ) (A B C D:Row) : Bool :=
  good m A B.X C.Y D.Z && good m B A.X D.Y C.Z &&
  good m C D.X A.Y B.Z && good m D C.X B.Y A.Z

def rows (m n:ℕ) : List Row :=
  (List.range 6).flatMap fun a=>
  (List.range (a+1)).flatMap fun b=>
  (List.range (a+1)).filterMap fun c=>
    let d:=n-(a+b+c)
    if a+b+c+d=n ∧ d≤a ∧ m+n+2*a≤20+lim m then some ⟨a,b,c,d⟩ else none

structure Strip where
  a : Row
  b : Row
  c : Row
  d : Row

def choices (m a b c d:ℕ) : List Strip :=
  (rows m a).flatMap fun A=>(rows m b).flatMap fun B=>
    (rows m c).flatMap fun C=>(rows m d).filterMap fun D=>
      if inside m A B C D then some ⟨A,B,C,D⟩ else none

def strips (m:ℕ) : List Strip :=
  (List.range 9).flatMap fun a=>(List.range (a+1)).flatMap fun b=>
    if a+b≤8 ∧ m≤2*(a+b) ∧ (b=0 ∨ a≤lim m) then
      (List.range (a+b+1)).flatMap fun c=>
        let d:=m-(a+b+c)
        if a+b+c+d=m ∧ d≤c ∧ (d=0 ∨ c≤lim m) then choices m a b c d else []
    else []

/-! Each pair of rows describes one class of the original torus. -/
structure Cell where
  count:ℕ
  split:Bool
  deriving DecidableEq, Repr

structure Face where
  a:Cell
  b:Cell
  c:Cell
  d:Cell
  deriving DecidableEq, Repr

def group (a b:ℕ) : Cell := ⟨a+b,decide (0<a ∧ 0<b)⟩
def options (A B:Row) : List Face :=
  let a:=group A.o A.p
  let c:=group A.q A.r
  let b:=group B.o B.p
  let d:=group B.q B.r
  [⟨a,b,c,d⟩,⟨a,d,c,b⟩]

def sheets (m:ℕ) : List (Face × Face) :=
  ((strips m).flatMap fun t=>
    (options t.a t.b).flatMap fun P=>(options t.c t.d).map fun Q=>(P,Q)).eraseDups

def side1 (P:Face) := view (P.a.count+P.b.count+P.c.count+P.d.count)
  P.b.count P.c.count P.d.count
def side2 (P:Face) := view (P.a.count+P.b.count+P.c.count+P.d.count)
  P.d.count P.c.count P.b.count

def cross (x y:Side) (a b d:Cell) : Bool :=
  decide (0<x.num ∧ 0<y.num ∧ 2≤a.count) && !a.split &&
    (decide (3≤a.count) || (decide (0<b.count) && !x.thin) || (decide (0<d.count) && !y.thin))

def clear (x y:Side) (a b d:Cell) : Bool :=
  decide (a.count=0) || (decide (x.num+2*b.count≤8 ∧ y.num+2*d.count≤8) &&
    (!a.split || free x b.count || free y d.count))

structure Mark where
  ok:Bool
  left:Bool
  right:Bool
  any:Bool

def scan (P:Face) (x y:Side) : Mark :=
  let a:=cross x y P.a P.b P.d
  let b:=cross x y P.b P.a P.c
  let c:=cross x y P.c P.d P.b
  let d:=cross x y P.d P.c P.a
  ⟨clear x y P.a P.b P.d && clear x y P.b P.a P.c &&
   clear x y P.c P.d P.b && clear x y P.d P.c P.a &&
   (x.thin || !((a && b) || (c && d))) && (y.thin || !((a && d) || (b && c))),
   (a && decide (0<P.b.count)) || (b && decide (0<P.a.count)) ||
   (c && decide (0<P.d.count)) || (d && decide (0<P.c.count)),
   (a && decide (0<P.d.count)) || (d && decide (0<P.a.count)) ||
   (b && decide (0<P.c.count)) || (c && decide (0<P.b.count)),
    a || b || c || d⟩

def permit (a b c:Mark) := a.ok && !(a.left && b.any) && !(a.right && c.any)
def fits (P Q R S:Face) : Bool :=
  let p:=scan P (side1 R) (side2 S)
  let q:=scan Q (side1 S) (side2 R)
  let r:=scan R (side1 P) (side2 Q)
  let s:=scan S (side1 Q) (side2 P)
  permit p r s && permit q s r && permit r p q && permit s q p

def exclude (m:ℕ) : Bool :=
  (sheets m).all fun p=>(sheets (19-m)).all fun q=> !(fits p.1 p.2 q.1 q.2)


end Torus.Weave
