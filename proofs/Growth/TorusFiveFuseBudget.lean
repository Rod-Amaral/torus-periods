import TorusFiveFuseCounts
namespace Torus.Pencil.Fuse
open Finset

def skips (e f:Map) (i j s:K):Prop :=
  (∀k,e (i+1) k=e i j→f (i+1) k≠f i j+s) ∧
  (∀k,e (i-1) k=e i j→f (i-1) k≠f i j-s)

def pressure (e:Map) (r:K) (d:ℕ) (i u:K) := d+6*side e r i u

structure Bounds (e f:Map) (r:K) (d R:ℕ) : Prop where
  nz:r≠0
  many:27≤R
  extra:d=0→27<R
  first:∀i j, same e f i (e i j) (f i j)<size e i (e i j)→
    pressure e r d i (e i j)+18*(size e i (e i j)-same e f i (e i j) (f i j))≤27
  last:∀i j,R+6*cross e i (e i j)+18*(same e f i (e i j) (f i j)-1)+
    (if 0<pressure e r d i (e i j) then 27 else 0)≤81
  free:∀i j,0<pressure e r d i (e i j)→∃s,skips e f i j s

variable {e f:Map} {i j k u v w r:K} {d R:ℕ}
variable (B:Bounds e f r d R) (miss:∀i j,e i j≠w)

include B miss

theorem thin (i j:K) : same e f i (e i j) (f i j)≤2:=by
  have H:=B.last i j
  have Q:=B.many
  split at H
  · omega
  next h=>
    unfold pressure at h
    have T:=B.extra (by omega)
    have S:=adjacent (i:=i) miss (miss i j) B.nz
    unfold cross at H
    omega

theorem quiet (i u:K):size e i u≤2:=by
  by_contra! h
  have hi:=bound e i u
  obtain ⟨j,rfl⟩:=holds (show 0<size e i u by omega)
  have D (k:K) (q:e i k=e i j) : 2≤same e f i (e i j) (f i k):=by
    have E:=B.first i k
    rw [q] at E
    by_contra! n
    have:=E (by omega)
    omega
  have allf (k:K) (q:e i k=e i j):f i k=f i j:=by
    by_contra n
    have:=split_same e f i (e i j) n
    have:=D k q
    have:=D j rfl
    omega
  have G:size e i (e i j)≤same e f i (e i j) (f i j):=by
    apply card_le_card
    intro k g
    have V:=(mem_filter.mp g).2
    exact mem_filter.mpr ⟨mem_univ _,V,allf k V⟩
  have:=thin B miss i j
  omega

theorem charge (i u:K) (n:u≠w) : 0<pressure e r d i u:=by
  have H:=adjacent (i:=i) miss n B.nz
  have:=quiet B miss (i+1) u
  have:=quiet B miss (i-1) u
  unfold pressure;omega

theorem present (i u:K) (n:u≠w):0<size e i u:=by
  by_contra! h
  have o (j:K):e i j≠u:=by
    intro h'
    have g:=held e i j
    rw [h'] at g;omega
  have F:=fill (e:=e) (i:=i) (fun j=>third _ _ _ _ (o 0) (miss i 0) n (miss i j))
  have:=quiet B miss i (e i 0)
  omega

theorem once (i j:K):same e f i (e i j) (f i j)≤1:=by
  have H:=B.last i j
  rw [ite_eq_left (charge B miss i _ (miss i j))] at H
  have:=B.many
  have:=present B miss (i+1) _ (miss i j)
  have:=present B miss (i-1) _ (miss i j)
  unfold cross at H;omega

theorem spread (i:K) (m:2≤size e i u):
    2≤size e (i+1) u ∨ 2≤size e (i-1) u:=by
  obtain ⟨j,rfl⟩:=holds (show 0<size e i u by omega)
  have:=once B miss i j
  have G:=B.first i j (by omega)
  have W:=adjacent (i:=i) miss (miss i j) B.nz
  unfold pressure at G;omega

#print axioms spread

end Torus.Pencil.Fuse
