import TorusSlice

/-!
# Rigidity of maximal rows

We retain only points private to their row's plane arc (its copies in
other rows are harmless). Partitioning these points by a tilted row
at any common low digit gives large planar arcs again. The intersection
bound forces each part to come from a single row arc. Induction on
digits then rules out two different arcs.
-/
namespace Torus

namespace RowRigidity

variable {q p k : ℕ} {ι : Type}

/-- Total possible loss per row from removing intersections. -/
private def loss (q : ℕ) := 4 * (q - 1)

/-- For q = 2 a single row's loss suffices, via a complementary part. -/
private def deficit (q : ℕ) := if q = 2 then 4 else q * loss q

private theorem estimates (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p)) :
    q < p ∧ 2 * loss q < p+1 ∧ deficit q + 3 ≤ p+1 ∧
    q * (2*(deficit q+1)+2) + deficit q < p+1 := by
  rcases range with ⟨rfl,h⟩ | ⟨h,hp⟩
  · norm_num [loss,deficit]
    omega
  · have eq : loss q + 4 = 4*q := by unfold loss; omega
    rw [deficit, ite_eq_right (by omega : q ≠ 2)]
    have h2 := Nat.mul_le_mul_right q (show 1 ≤ q by omega)
    have h3 := Nat.mul_le_mul_right (q*q) (show 1 ≤ q by omega)
    refine ⟨by nlinarith,by nlinarith,?_,?_⟩
    · nlinarith [congrArg (q * ·) eq]
    · nlinarith [congrArg (q * ·) eq,congrArg ((q*q) * ·) eq]

private def IntersectionBound (p : ℕ) : Prop :=
  ∀ A B : Finset (XY p), Arc A → Arc B → A.card = p+1 → B.card ≤ p+1 →
    3 ≤ B.card → ¬ B ⊆ A → (A ∩ B).card ≤ 2*(p+2-B.card)+2

private def part (V : Finset ι) (w : ι → ZMod q) (d : ZMod q) :=
  V.filter (fun i => w i = d)

private theorem mem_part {V : Finset ι} {w : ι → ZMod q} {d : ZMod q} {i : ι} :
    i ∈ part V w d ↔ i ∈ V ∧ w i = d := Finset.mem_filter

private theorem part_sum [NeZero q] (V : Finset ι) (w : ι → ZMod q) :
    ∑ d, (part V w d).card = V.card := by
  simpa only [part,Finset.mem_univ,Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter V Finset.univ w

variable {S : ZMod q → Finset (XY p)} {R : ι → ZMod q} {G : ι → XY p}

/-- Each private row still contains nearly all of its original points. -/
private theorem private_card [NeZero q] [Fintype ι] (hp : p.Prime)
    (bound : IntersectionBound p)
    (hs : ∀ r, S r = (part Finset.univ R r).image G)
    (ha : ∀ r, Arc (S r)) (hc : ∀ r, (S r).card=p+1)
    (V : Finset ι) (hv : ∀ i, i ∈ V ↔ ∀ s, G i ∈ S s → S (R i) = S s) (r : ZMod q) :
    p + 1 ≤ (part V R r).card + loss q := by
  classical
  let T (s : ZMod q) := if S s = S r then (∅ : Finset (XY p)) else S r ∩ S s
  have card (s : ZMod q) : (T s).card ≤ 4 := by
    unfold T
    split
    · simp
    next h =>
      have ne : ¬ S s ⊆ S r := fun sub =>
        h (Finset.eq_of_subset_of_card_le sub (by rw [hc,hc]))
      have eq := bound _ _ (ha r) (ha s) (hc r) (hc s).le
        (by rw [hc]; have := hp.two_le; omega) ne
      rw [hc] at eq
      omega
  let U := (Finset.univ.erase r).biUnion T
  have small : U.card ≤ loss q := by
    simpa [U,Finset.card_erase_of_mem,loss,Nat.mul_comm] using
      Finset.card_biUnion_le_card_mul (Finset.univ.erase r) T 4 (fun s _ => card s)
  have sub : S r ⊆ (part V R r).image G ∪ U := by
    intro x hx
    have mem := hx
    rw [hs] at mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
    have ir := (mem_part.mp hi).2
    by_cases vi : i ∈ V
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨i,mem_part.mpr ⟨vi,ir⟩,rfl⟩))
    rw [hv] at vi
    push Not at vi
    obtain ⟨s,hg,hne⟩ := vi
    rw [ir] at hne
    refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨s,Finset.mem_erase.mpr ⟨(fun e => hne (congrArg S e.symm)),Finset.mem_univ _⟩,?_⟩))
    rw [show T s = S r ∩ S s by simp [T,Ne.symm hne]]
    exact Finset.mem_inter.mpr ⟨hx,hg⟩
  exact (hc r).symm.le.trans ((Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le small)))

private theorem contained [NeZero q]
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p))
    (bound : IntersectionBound p) (ha : ∀ r, Arc (S r)) (hc : ∀ r, (S r).card=p+1)
    (B : Finset (XY p)) (hb : Arc B) (small : B.card ≤ p+1)
    (large : p+1 ≤ B.card + deficit q) (cov : ∀ x ∈ B, ∃ r, x ∈ S r) :
    ∃ r, B ⊆ S r := by
  classical
  have sizes := estimates range
  by_contra! h
  let A (r : ZMod q) := S r ∩ B
  have card (r : ZMod q) : (A r).card ≤ 2*(deficit q + 1)+2 := by
    exact (bound _ _ (ha r) hb (hc r) small (by omega) (h r)).trans (by omega)
  have sub : B ⊆ Finset.univ.biUnion A := by
    intro x hx
    obtain ⟨r, hr⟩ := cov x hx
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hr,hx⟩⟩
  have num := (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le_card_mul _ A _ (fun r _ => card r))
  rw [Finset.card_univ,ZMod.card] at num
  omega



private theorem total [NeZero q] {V : Finset ι}
    (rows : ∀ r, p+1 ≤ (part V R r).card + loss q) :
    q*(p+1) ≤ V.card + q * loss q := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => rows r)
  rw [Finset.sum_add_distrib (f:=fun r => (part V R r).card),part_sum] at hh
  simpa using hh

private theorem complementary {V : Finset ι}
    (h₂ : q = 2) (w : ι → ZMod q) (d : ZMod q) :
    ∃ e, (part V w d).card + (part V w e).card = V.card ∧
      ∀ i, w i = d ∨ w i = e := by
  subst q
  let e := d+1
  have ne : d ≠ e := by simp [e]
  have same : ({d,e} : Finset (ZMod 2)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [ne])
  refine ⟨e,?_,?_⟩
  · have hh := part_sum V w
    rw [← same,Finset.sum_pair ne] at hh
    exact hh
  · intro i
    have hh : w i ∈ ({d,e} : Finset (ZMod 2)) := by rw [same]; exact Finset.mem_univ _
    simpa using hh

/-- Under any partition into q parts of size at most p+1, the total deficit
bounds the individual deficits. For q=2, if one part were too small, its
complement would come from a single arc, forcing a whole other retained row
back into that small part. -/
private theorem all_large [NeZero q] {V : Finset ι} (w : ι → ZMod q)
    (rows : ∀ r, p+1 ≤ (part V R r).card + loss q) (diff : ∃ r s, S r ≠ S s)
    (small : ∀ d, (part V w d).card ≤ p+1)
    (one : ∀ d, p+1 ≤ (part V w d).card + deficit q →
      ∃ s, ∀ i ∈ part V w d, S (R i) = S s) :
    ∀ d, p+1 ≤ (part V w d).card + deficit q := by
  classical
  intro d
  have tot := total rows
  by_cases h₂ : q = 2
  · obtain ⟨e,he,choice⟩ := complementary (V:=V) h₂ w d
    by_contra! h
    obtain ⟨s,hs⟩ := one e (by
      simp only [deficit,h₂,↓reduceIte,loss] at tot h ⊢
      omega)
    obtain ⟨r, hr⟩ : ∃ r, S r ≠ S s := by
      obtain ⟨r,t,hne⟩ := diff
      by_cases rs : S r = S s
      · exact ⟨t,fun eq => hne (rs.trans eq.symm)⟩
      exact ⟨r,rs⟩
    have sub : part V R r ⊆ part V w d := by
      intro i hi
      obtain ⟨vi,ri⟩ := mem_part.mp hi
      refine mem_part.mpr ⟨vi,(choice i).resolve_right (fun iw => hr ?_)⟩
      rw [← ri]
      exact hs i (mem_part.mpr ⟨vi,iw⟩)
    have h' := (rows r).trans (Nat.add_le_add_right (Finset.card_le_card sub) _)
    rw [show loss q = deficit q by simp [h₂,loss,deficit]] at h'
    omega
  · have s := Finset.sum_le_card_nsmul (Finset.univ.erase d)
      (fun r => (part V w r).card) (p+1) (fun r _ => small r)
    rw [Finset.card_erase_of_mem (Finset.mem_univ d),Finset.card_univ,ZMod.card,
      smul_eq_mul] at s
    have delt := Finset.add_sum_erase Finset.univ (fun r => (part V w r).card)
      (Finset.mem_univ d)
    rw [part_sum] at delt
    have eq : q * (p+1) = (q-1) * (p+1) + (p+1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_one_add_one (NeZero.ne q)]
    rw [deficit,ite_eq_right h₂]
    omega



private theorem digit_const [Fact q.Prime] {V : Finset ι}
    (diff : ∃ i ∈ V, ∃ j ∈ V, S (R i) ≠ S (R j))
    (d : ι → ZMod q)
    (same : ∀ c : ZMod q, ∀ i ∈ V, ∀ j ∈ V,
      R i - c*d i = R j - c*d j → S (R i) = S (R j)) :
    ∀ i ∈ V, ∀ j ∈ V, d i = d j := by
  have pair (i) (hi : i ∈ V) (j) (hj : j ∈ V) (hne : S (R i) ≠ S (R j)) : d i = d j := by
    by_contra h
    apply hne
    let c := (R i - R j) / (d i - d j)
    have hc : c*(d i - d j) = R i - R j := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    apply same c i hi j hj
    linear_combination -hc
  obtain ⟨x,hx,y,hy,ne⟩ := diff
  have all (i) (hi : i ∈ V) : d i = d x := by
    by_cases h : S (R i) = S (R x)
    · exact (pair i hi y hy (h.symm ▸ ne)).trans (pair x hx y hy ne).symm
    exact pair i hi x hx h
  exact fun i hi j hj => (all i hi).trans (all j hj).symm

/-- All points with a fixed value of x - c d belong to a cyclic coset,
where d is the next digit after a common prefix of modulus m. -/
private theorem tilt [NeZero q] (f : ι → Point) (V : Finset ι) (m : ℤ)
    (base : ∀ i ∈ V, ∀ j ∈ V, (f i).2 ≡ (f j).2 [ZMOD m])
    (c e : ZMod q) :
    let w : ι → ZMod q := fun i => (f i).1 - c * ↑((f i).2 / m)
    ∀ i ∈ part V w e, ∀ j ∈ part V w e, ∀ l ∈ part V w e,
      Line q (q^k) (f i) (f j) (f l) := by
  intro w i hi j hj l hl
  have move (t) (ht : t ∈ part V w e) :
      ∃ a : ℤ, (f t).1 - (f i).1 ≡ a*c.val [ZMOD q] ∧ (f t).2 - (f i).2 = a*m := by
    have hh := (mem_part.mp ht).2.trans (mem_part.mp hi).2.symm
    have eq := base t (mem_part.mp ht).1 i (mem_part.mp hi).1
    have et := Int.emod_add_mul_ediv (f t).2 m
    rw [show (f t).2 % m = (f i).2 % m from eq] at et
    refine ⟨(f t).2 / m - (f i).2 / m,?_,?_⟩
    · rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,
        ZMod.natCast_zmod_val,Int.cast_sub,Int.cast_sub]
      unfold w at hh
      linear_combination hh
    · linear_combination (Int.emod_add_mul_ediv (f i).2 m) - et
  obtain ⟨a,ax,ay⟩ := move j hj
  obtain ⟨b,bx,by'⟩ := move l hl
  exact ⟨a,b,c.val,m,ax,by rw [ay],bx,by rw [by']⟩


private theorem congruence_step [Fact q.Prime] (f : ι → Point) (V : Finset ι)
    (diff : ∃ i ∈ V, ∃ j ∈ V, S ((f i).1 : ZMod q) ≠ S ((f j).1 : ZMod q))
    (classify : ∀ w : ι → ZMod q,
      (∀ e, ∀ i ∈ part V w e, ∀ j ∈ part V w e, ∀ l ∈ part V w e,
        Line q (q^k) (f i) (f j) (f l)) →
      ∀ i ∈ V, ∀ j ∈ V, w i = w j → S ((f i).1 : ZMod q) = S ((f j).1 : ZMod q))
    (m : ℤ)
    (base : ∀ i ∈ V, ∀ j ∈ V, (f i).2 ≡ (f j).2 [ZMOD m]) :
    ∀ i ∈ V, ∀ j ∈ V, (f i).2 ≡ (f j).2 [ZMOD m*q] := by
  let d : ι → ZMod q := fun i => ↑((f i).2 / m)
  let r : ι → ZMod q := fun i => (f i).1
  have eq := digit_const (S:=S) (R:=r) diff d (fun c =>
    classify (fun i => r i - c*d i) (tilt f V m base c))
  intro i hi j hj
  have hd := (ZMod.intCast_eq_intCast_iff _ _ q).mp (eq i hi j hj)
  have he := ((hd.mul_left' (c:=m)).add_left ((f i).2 % m))
  rw [Int.emod_add_mul_ediv, show (f i).2 % m = (f j).2 % m from base i hi j hj,
    Int.emod_add_mul_ediv] at he
  exact he

end RowRigidity

open RowRigidity in
/-- At the upper bound, all first-coordinate slices have the same plane image. -/
theorem common_rows {q p k : ℕ} (hq : q.Prime) (hp : p.Prime)
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p))
    (upper : tau p p ≤ p+1)
    (bound : ∀ A B : Finset (XY p), Arc A → Arc B → A.card = p+1 → B.card ≤ p+1 →
      3 ≤ B.card → ¬ B ⊆ A → (A ∩ B).card ≤ 2*(p+2-B.card)+2)
    {ι : Type} [Fintype ι] (f : ι → Point) (cap : Cap (q*p) (q^k*p) f)
    (S : ZMod q → Finset (XY p))
    (hs : ∀ r, S r = (Finset.univ.filter (fun i => ((f i).1 : ZMod q) = r)).image
      (fun i => xy p (f i)))
    (ha : ∀ r, Arc (S r)) (hc : ∀ r, (S r).card=p+1) : ∀ r s, S r = S s := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  let R (i : ι) : ZMod q := (f i).1
  let G (i : ι) := xy p (f i)
  let V := Finset.univ.filter fun i => ∀ s, G i ∈ S s → S (R i) = S s
  have hv : ∀ i, i ∈ V ↔ ∀ s, G i ∈ S s → S (R i) = S s := by simp [V]
  have sizes := estimates range
  have rows := private_card (R:=R) (G:=G) hp bound hs ha hc V hv
  intro r s
  by_contra rs
  have inhabit (a) : ∃ i ∈ V, R i = a := by
    have := rows a
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (part V R a).card by omega)
    exact ⟨i,mem_part.mp hi⟩
  obtain ⟨i,vi,ri⟩ := inhabit r
  obtain ⟨j,vj,rj⟩ := inhabit s
  have diff : ∃ i ∈ V, ∃ j ∈ V, S (R i) ≠ S (R j) :=
    ⟨i,vi,j,vj,by rw [ri,rj]; exact rs⟩
  have classify (w : ι → ZMod q)
      (loc : ∀ e, ∀ i ∈ part V w e, ∀ j ∈ part V w e, ∀ l ∈ part V w e,
        Line q (q^k) (f i) (f j) (f l)) :
      ∀ i ∈ V, ∀ j ∈ V, w i = w j → S (R i) = S (R j) := by
    have arcs (e) := slice_arc hq hp sizes.1 upper f cap _ (loc e)
    have one (e) (large : p+1 ≤ (part V w e).card + deficit q) :
        ∃ a, ∀ i ∈ part V w e, S (R i) = S a := by
      obtain ⟨small,rest⟩ := arcs e
      obtain ⟨arc,card⟩ := rest (by omega)
      have cov : ∀ x ∈ (part V w e).image G, ∃ a, x ∈ S a := by
        intro x hx
        obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hx
        refine ⟨R l, ?_⟩
        rw [hs]
        exact Finset.mem_image.mpr
          ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
      obtain ⟨a,sub⟩ := contained range bound ha hc _ arc (by rw [card]; exact small)
        (by rw [card]; exact large) cov
      exact ⟨a,fun l hl => (hv l).mp (mem_part.mp hl).1 a
        (sub (Finset.mem_image.mpr ⟨l,hl,rfl⟩))⟩
    have large := all_large (S:=S) w rows ⟨r,s,rs⟩ (fun e => (arcs e).1) one
    intro x hx y hy hxy
    obtain ⟨a,eq⟩ := one (w y) (large (w y))
    exact (eq x (mem_part.mpr ⟨hx,hxy⟩)).trans (eq y (mem_part.mpr ⟨hy,rfl⟩)).symm
  have same (b : ℕ) : ∀ i ∈ V, ∀ j ∈ V, (f i).2 ≡ (f j).2 [ZMOD (q^b : ℕ)] := by
    induction b with
    | zero => simp [Int.ModEq]
    | succ b ih =>
      rw [pow_succ, Nat.cast_mul]
      exact congruence_step (S:=S) (k:=k) f V diff classify _ ih
  have flat : ∀ i ∈ V, ∀ j ∈ V, ∀ l ∈ V, Line q (q^k) (f i) (f j) (f l) := by
    intro x hx y hy z hz
    exact ⟨(f y).1 - (f x).1,(f z).1 - (f x).1,1,0,by simp,
      by simpa using (same k y hy x hx).sub_right (f x).2,
      by simp,by simpa using (same k z hz x hx).sub_right (f x).2⟩
  have small := (slice_arc hq hp sizes.1 upper f cap V flat).1
  have tot := total rows
  have big := Nat.mul_le_mul_right (p+1-loss q) hq.two_le
  have eq : q * (p+1-loss q) + q * loss q = q*(p+1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  omega

end Torus
