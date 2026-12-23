import TorusFiveSquareSlots
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

def score (x:V) (d:U) := (slots x ∩ block d).card
set_option maxHeartbeats 15000000

theorem score1 (h:Lead 8 x d) (hd:d≠0) : 1 ≤ score x d:=
  (by decide +kernel:∀x:V,∀d:U,times 8 x=ink d→d≠0→1 ≤ score x d) x d h hd
theorem score2 (h:Lead 4 x d) (hd:d≠0) : 2 ≤ score x d:=
  (by decide +kernel:∀x:V,∀d:U,times 4 x=ink d→d≠0→2 ≤ score x d) x d h hd
theorem score4 (h:Lead 2 x d) (hd:d≠0) : 4 ≤ score x d:=
  (by decide +kernel:∀x:V,∀d:U,times 2 x=ink d→d≠0→4 ≤ score x d) x d h hd
theorem score8 (h:Lead 1 x d) (hd:d≠0) : 8 ≤ score x d:=
  (by decide +kernel:∀x:V,∀d:U,times 1 x=ink d→d≠0→8 ≤ score x d) x d h hd

theorem score_zero (h:Lead 1 x 0) : x=0:=by
  change times 1 x=0 at h
  simpa [times] using h

theorem cd (h:d≠0) (e:U) : e+d≠e:=by simpa using h

variable (B:Board)
def Board.top (i:I) := digit 1 (B.z i)
def Board.mark (i:I) := digit 2 (B.z i)
def Board.bit (i:I) := digit 4 (B.z i)
def Board.suit (d:U) := univ.filter (fun i=>B.top i=d)
def Board.cell (d e:U) := (B.suit d).filter (fun i=>B.mark i=e)
def Board.n (d:U) := (B.suit d).card
def Board.cnt (d e:U) := (B.cell d e).card

theorem Board.pos (e:U) : 0 < B.n e ↔ ∃i,B.top i=e:=by simp [n,suit,card_pos,Finset.Nonempty]
theorem Board.on (e f:U) : 0 < B.cnt e f ↔ ∃i,B.top i=e ∧ B.mark i=f:=by
  simp [cnt,cell,suit,card_pos,Finset.Nonempty]

theorem Board.prim (h:B.top j=B.top i+d) : Lead 8 (B.vec i j) d:=by
  have E:=first (B.z j) (B.z i)
  change Lead 8 _ (B.top j-B.top i) at E
  rwa [h,add_sub_cancel_left] at E
theorem Board.snd (h:B.top j=B.top i) (g:B.mark j=B.mark i+d) : Lead 4 (B.vec i j) d:=by
  have E:=second (B.prim (show B.top j=B.top i+0 by simpa using h))
  change Lead 4 _ (B.mark j-B.mark i) at E
  rwa [g,add_sub_cancel_left] at E
theorem Board.trd (h:B.top j=B.top i) (g:B.mark j=B.mark i) (t:B.bit j=B.bit i+d) :
    Lead 2 (B.vec i j) d:=by
  have E:=third (B.snd h (show B.mark j=B.mark i+0 by simpa using g))
  change Lead 2 _ (B.bit j-B.bit i) at E
  rwa [t,add_sub_cancel_left] at E
theorem Board.ne (h:Lead a (B.vec i j) d) (hd:d≠0) : i≠j:=by
  rintro rfl
  exact h.ne hd (sub_self _)

#print axioms score1

end Torus.Sixteen
