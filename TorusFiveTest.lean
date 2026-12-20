import TorusFiveRange

/-! A small reflection test for a profile with one balanced inclination.
    A row lists the five multiplicities in residue order. -/
namespace Torus.Five.Profile.Test
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

structure V where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq, BEq

def one (n : ℕ) : V := ⟨n,5-n,0,0,0⟩

def opts : List V := [
  ⟨4,1,0,0,0⟩, ⟨4,0,1,0,0⟩, ⟨4,0,0,1,0⟩, ⟨4,0,0,0,1⟩, ⟨1,4,0,0,0⟩,
  ⟨0,4,1,0,0⟩, ⟨0,4,0,1,0⟩, ⟨0,4,0,0,1⟩, ⟨1,0,4,0,0⟩, ⟨0,1,4,0,0⟩,
  ⟨0,0,4,1,0⟩, ⟨0,0,4,0,1⟩, ⟨1,0,0,4,0⟩, ⟨0,1,0,4,0⟩, ⟨0,0,1,4,0⟩,
  ⟨0,0,0,4,1⟩, ⟨1,0,0,0,4⟩, ⟨0,1,0,0,4⟩, ⟨0,0,1,0,4⟩, ⟨0,0,0,1,4⟩,
  ⟨3,2,0,0,0⟩, ⟨3,0,2,0,0⟩, ⟨3,0,0,2,0⟩, ⟨3,0,0,0,2⟩, ⟨2,3,0,0,0⟩,
  ⟨0,3,2,0,0⟩, ⟨0,3,0,2,0⟩, ⟨0,3,0,0,2⟩, ⟨2,0,3,0,0⟩, ⟨0,2,3,0,0⟩,
  ⟨0,0,3,2,0⟩, ⟨0,0,3,0,2⟩, ⟨2,0,0,3,0⟩, ⟨0,2,0,3,0⟩, ⟨0,0,2,3,0⟩,
  ⟨0,0,0,3,2⟩, ⟨2,0,0,0,3⟩, ⟨0,2,0,0,3⟩, ⟨0,0,2,0,3⟩, ⟨0,0,0,2,3⟩,
  ⟨2,2,0,1,0⟩, ⟨2,1,2,0,0⟩, ⟨0,2,2,0,1⟩, ⟨2,0,0,2,1⟩, ⟨0,2,1,2,0⟩,
  ⟨1,0,2,2,0⟩, ⟨2,0,1,0,2⟩, ⟨1,2,0,0,2⟩, ⟨0,0,2,1,2⟩, ⟨0,1,0,2,2⟩,
  ⟨5,0,0,0,0⟩, ⟨0,5,0,0,0⟩, ⟨0,0,5,0,0⟩, ⟨0,0,0,5,0⟩, ⟨0,0,0,0,5⟩]

def V.get (r : V) (x : K) := match x.val with
  | 0 => r.a
  | 1 => r.b
  | 2 => r.c
  | 3 => r.d
  | _ => r.e

def V.num (r : V) (i : K) := r.get i + 6*r.get (1+i) + 36*r.get (2+i) +
  216*r.get (3+i) + 1296*r.get (4+i)

def entries : List K := [0,1,2,3,4]
def slopes : List K := [1,2,3,4]

def tri (x y z : ℕ) := y == 0 || z == 0 || x == 0 || x+y+z ≤ 6

def pair (r : V) (i j : K) (u v : V) :=
  (entries.all fun z => decide (r.get z + u.get (z+i) + v.get (z+j) ≤ 5)) &&
  (slopes.all fun s => tri r.a (u.get (s*i)) (v.get (s*j)) &&
    tri r.b (u.get (1+s*i)) (v.get (1+s*j)))

structure Pair where
  u : V
  v : V
  num : ℕ

def pairs (r : V) (i j : K) : List Pair :=
  opts.flatMap fun u => (opts.filter (pair r i j u)).map fun v =>
    ⟨u,v,u.num i + v.num j⟩

def pos (a : ℕ) := if a=0 then 0 else 1

def sparse (a b c d e : ℕ) :=
  decide (a+b+c+d+e ≤ 6) || decide (pos a+pos b+pos c+pos d+pos e ≤ 2)

def test (r u v w z : V) :=
  slopes.all fun s => entries.all fun t =>
    sparse (r.get t) (u.get (t+s*1)) (v.get (t+s*2)) (w.get (t+s*3)) (z.get (t+s*4))

def check (r : V) : Bool :=
  let l := pairs r 1 2
  let m := pairs r 3 4
  let g := r.num 0
  l.all fun p => m.all fun q =>
    !(g+p.num+q.num == 7775) || !test r p.u p.v q.u q.v ||
    (decide (p.u=r) && decide (p.v=r) && decide (q.u=r) && decide (q.v=r))

end Torus.Five.Profile.Test
