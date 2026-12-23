import TorusFiveSquareHatch
namespace Torus.Sixteen
open Finset

variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

/-! The four counts in one parity class, starting with a largest count.
The three sides record only what the neighboring classes can detect. -/
structure Row where
  o:ℕ
  p:ℕ
  q:ℕ
  r:ℕ
  deriving DecidableEq, Repr

structure Side where
  num:ℕ
  thin:Bool
  has:Bool
  deriving DecidableEq, Repr

structure Demand where
  ok:Bool
  x:Bool
  y:Bool
  z:Bool

def Row.num (A:Row) := A.o+A.p+A.q+A.r
def view (n a b c:ℕ) : Side := ⟨n,decide (b=0 ∧ c=0),decide (0<a ∨ 0<b ∧ 0<c)⟩
def Row.X (A:Row) := view A.num A.p A.q A.r
def Row.Y (A:Row) := view A.num A.q A.p A.r
def Row.Z (A:Row) := view A.num A.r A.p A.q

def free (u:Side) (m:ℕ) := u.thin && decide (u.num+2*m≤4)
def vacant (u:Side) (m:ℕ) := decide (u.num=0 ∧ m=0)
def demand (n:ℕ) (u v w:Side) (a b c d:ℕ) : Demand :=
  if a=0 then ⟨true,false,false,false⟩ else
  let space:=decide (u.num+2*b≤8 ∧ v.num+2*c≤8 ∧ w.num+2*d≤8)
  if a=1 ∨ (n+2*a≤9 ∧ (vacant u b ∨ vacant v c ∨ vacant w d)) then
    ⟨space,false,false,false⟩
  else
    let x:=free u b
    let y:=free v c
    let z:=free w d
    ⟨space && (if 3≤a then x && y && z else x || y || z),
      x && !y && !z, y && !x && !z, z && !x && !y⟩

def net (u v w:Side) (a b c d:Demand) : Bool :=
  a.ok && b.ok && c.ok && d.ok &&
  (u.thin || !((a.y && b.y) || (a.z && b.z) || (c.y && d.y) || (c.z && d.z))) &&
  (v.thin || !((a.x && c.x) || (a.z && c.z) || (b.x && d.x) || (b.z && d.z))) &&
  (w.thin || !((a.x && d.x) || (a.y && d.y) || (b.x && c.x) || (b.y && c.y)))

def feasible (A:Row) (u v w:Side) : Bool :=
  !(decide (0<A.o ∧ 0<A.p ∧ 0<A.q ∧ 0<A.r) && u.has && v.has && w.has) &&
  !(decide (4≤A.o ∧ 0<u.num ∧ 0<v.num ∧ 0<w.num)) &&
  net u v w (demand A.num u v w A.o A.p A.q A.r) (demand A.num u v w A.p A.o A.r A.q)
    (demand A.num u v w A.q A.r A.o A.p) (demand A.num u v w A.r A.q A.p A.o)

def conserve (A B C D:Row) : Bool :=
  feasible A B.X C.Y D.Z && feasible B A.X D.Y C.Z &&
  feasible C D.X A.Y B.Z && feasible D C.X B.Y A.Z

def menu (n:ℕ) : List Row :=
  (List.range 5).flatMap fun a=>
  (List.range (a+1)).flatMap fun b=>
  (List.range (a+1)).filterMap fun c=>
    let d:=n-(a+b+c)
    if a+b+c+d=n ∧ d≤a ∧ n+2*a≤13 then some ⟨a,b,c,d⟩ else none

def reject (a b c d:ℕ) : Bool :=
  (menu a).all fun A=>(menu b).all fun B=>(menu c).all fun C=>(menu d).all fun D=>
     !(conserve A B C D)

def forbid (a:ℕ) : Bool :=
  (List.range (a+1)).all fun b=>(List.range (b+1)).all fun c=>
    let d:=15-(a+b+c)
    if a+b+c+d=15 ∧ d≤c then reject a b c d else true

def sorted (a b c d:ℕ) := d≤c ∧ c≤b ∧ b≤a ∧ a≤8 ∧ a+b+c+d=15

theorem absent (h:∀a:Fin 9,forbid a.val=true) {A B C D:Row}
    (l:sorted A.num B.num C.num D.num) (ha:A∈menu A.num) (hb:B∈menu B.num)
    (hc:C∈menu C.num) (hd:D∈menu D.num) : conserve A B C D=false:=by
  obtain ⟨dc,cb,ba,le,tot⟩:=l
  have E:=h ⟨A.num,by omega⟩
  change forbid A.num=true at E
  have S:=List.all_eq_true.mp (List.all_eq_true.mp E B.num (List.mem_range.mpr (by omega)))
    C.num (List.mem_range.mpr (by omega))
  dsimp only at S
  rw [show 15-(A.num+B.num+C.num)=D.num by omega,ite_eq_left (And.intro tot dc)] at S
  unfold reject at S
  simpa only [Bool.not_eq_true'] using
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp S _ ha) _ hb) _ hc) _ hd

#print axioms absent

end Torus.Sixteen
