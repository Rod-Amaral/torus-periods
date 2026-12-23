import TorusFiveSquareRoom
import TorusFiveSquareLace
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

theorem Lead.rev (h:Lead a (x-y) d) : Lead a (y-x) d:=by
  rw [←neg_sub,show -(x-y)=(0:V)-(x-y) by abel]
  have z:Lead a (0:V) 0:=by simp [Lead,times,ink]
  simpa only [zero_sub,minus] using z.sub h

variable (B:Board)
theorem Board.cat (i j k:I) : B.vec j k+B.vec i j=B.vec i k:=sub_add_sub_cancel _ _ _
theorem Board.lcut (i j k:I) : B.vec i k-B.vec i j=B.vec j k:=sub_sub_sub_cancel_right _ _ _
theorem Board.rcut (i j k:I) : B.vec k i-B.vec j i=B.vec k j:=by unfold vec;abel

def Board.pair (a d:U) :=
  ∃i j:I,B.top i=a ∧ B.top j=a ∧ B.mark j=B.mark i+d
def Board.thin (a d:U) := ∀e:U,e≠0→B.pair a e→e=d
def Board.dbl (a x e:U) := ∃i j:I,B.top i=a ∧ B.top j=a ∧
  B.mark i=x ∧ B.mark j=x ∧ B.bit j=B.bit i+e

theorem Board.abroad (u:B.top i=f) (w:B.top k=f+d) : Lead 8 (B.vec i k) d:=
  B.prim (by rw [u,w])

theorem Board.four (h:Lead 4 (B.vec i j) d) (q:Lead 8 (B.vec i k) e)
    (hd:d≠0) (he:e≠0) : det (B.vec i j) (B.vec i k)≠0:=
  B.exterior (B.ne h hd) q he h.even

theorem Board.two (h:Lead 2 (B.vec i j) d) (q:Lead 8 (B.vec i k) d)
    (hd:d≠0) : det (B.vec i j) (B.vec i k)=8:=
  eight h q (B.exterior (B.ne h hd) q hd h.even.even)

theorem Board.par (h:Lead 4 (B.vec i j) d) (v:Lead 4 (B.vec k l) d)
    (q:Lead 8 (B.vec i k) d) (hd:d≠0) : det (B.vec i j) (B.vec k l)=0:=by
  have s:Lead 8 (B.vec i l) d:=by
    rw [←B.lcut k i l]
    have t:=v.even.sub q.rev
    rw [zero_sub,minus] at t; exact t
  have r:Lead 8 (B.vec j k) d:=by
    rw [←B.lcut i j k]
    simpa only [sub_zero] using q.sub h.even
  apply force h v q (B.four h q hd hd)
  · rw [B.cat];exact B.four h s hd hd
  · have t:=B.four v q.rev hd hd
    rw [show B.vec k i= -B.vec i k by unfold vec;abel,
      show det (B.vec k l) (-B.vec i k)= -det (B.vec k l) (B.vec i k) by simp [det];ring] at t
    simpa only [neg_ne_zero] using t
  · rw [B.lcut]
    have t:=B.four v r.rev hd hd
    rw [show B.vec k j= -B.vec j k by unfold vec;abel,
      show det (B.vec k l) (-B.vec j k)= -det (B.vec k l) (B.vec j k) by simp [det];ring] at t
    simpa only [neg_ne_zero] using t

theorem Board.parallel_pairs (hd:d≠0) (hi:B.top i=f) (hk:B.top k=f)
    (h:Lead 4 (B.vec i j) d) (v:Lead 4 (B.vec k l) d)
    (p:B.pair (f+d) d) : det (B.vec i j) (B.vec k l)=0:=by
  obtain ⟨a,b,ha,hb,hc⟩:=p
  have w:=B.snd (hb.trans ha.symm) hc
  exact force_twice h v w (B.par h w (B.abroad hi ha) hd) (B.par v w (B.abroad hk ha) hd)

theorem Board.narrow (hd:d≠0) (a:B.dbl f g d) : B.thin (f+d) d:=by
  obtain ⟨i,j,hi,hj,mi,mj,l⟩:=a
  have h:=B.trd (hj.trans hi.symm) (mj.trans mi.symm) l
  rintro e he ⟨k,t,hk,ht,mt⟩
  have eq:=B.two h (B.abroad hi hk) hd
  have eq':=B.two h (B.abroad hi ht) hd
  have A:det (B.vec i j) (B.vec k t)=0:=by
    rw [←B.lcut i k t,sub_det,eq,eq',sub_self]
  by_contra ne
  have U:=cross42 (B.snd (ht.trans hk.symm) mt) h he hd ne
  rw [det_flip,A,neg_zero] at U
  exact (by decide:(0:H)≠8) U

#print axioms Board.narrow

end Torus.Sixteen
