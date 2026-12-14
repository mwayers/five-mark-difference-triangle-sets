import Std

/-!
Simultaneous optima for 10 · 41^a · 61^b five-mark rulers.

This file uses Lean 4.36.0 and Std. No Mathlib, external data files,
native evaluation, additional axioms or search software are needed.
The final theorem is MixedFive.simultaneous. The finite validation uses
kernel reduction. The two recurrences apply to arbitrary natural orders.

Reader's guide
  lower           counting, parity and the universal length-sum bounds
  layer           Cartesian product of labelled arrays
  through         three types of distances in a cyclic split
  both            complete coverage and the short differences imply optimality
  Realized        invariant transported to the next family
  Lift41.extend   multiplication by 41, starting from any realized family
  Lift61.extend   multiplication by 61
  mixed           induction on both parameters
  simultaneous    comparison with every valid family of the same order

The ten-ruler base case comes from Shehadeh, Kschischang, Sukmadji and
Kingsford, arXiv:2312.13415. The two relative arrays and two matrices
are explicit found witnesses. Each integer five-tuple denotes one column
of a difference matrix, or one row of a relative array.
-/

namespace MixedFive
structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def ordered (x : Row) : Prop := 0 < x.a ∧ x.a < x.b ∧ x.b < x.c ∧ x.c < x.d

instance (x : Row) : Decidable (ordered x) := by unfold ordered; infer_instance

def six (x : Row) : List Nat :=
  [x.a, x.b - x.a, x.c - x.b, x.d - x.c, x.b, x.d - x.b]

def four (x : Row) : List Nat :=
  [x.c - x.a, x.c, x.d - x.a, x.d]

def gaps (R : List Row) : List Nat := R.flatMap six ++ R.flatMap four

def total (R : List Row) : Nat := (R.map Row.d).sum

/-- A valid family with scope at most D. -/
def Valid (R : List Row) (D : Nat) : Prop :=
  (∀ x ∈ R, ordered x ∧ x.d ≤ D) ∧ (gaps R).Nodup

private theorem sum_perm {x y : List Nat} (h : x.Perm y) : x.sum = y.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih ig => exact ih.trans ig

/-- A strictly increasing list in (b,D] has at most D-b terms.
Its doubled sum is at least the sum obtained by counting up from b+1.
Filling the whole interval forces equality. -/
private theorem sorted_bounds (l : List Nat) (b D : Nat) (bd : b ≤ D)
    (h : l.Pairwise (· < ·)) (z : ∀ x ∈ l, b < x ∧ x ≤ D) :
    b + l.length ≤ D ∧
    l.length * (l.length+1) + 2*l.length*b ≤ 2*l.sum ∧
    (b + l.length = D → l.length*(l.length+1) + 2*l.length*b = 2*l.sum) := by
  induction l generalizing b with
  | nil => simp [bd]
  | cons a l ih =>
    obtain ⟨ha, hi⟩ := List.pairwise_cons.mp h
    obtain ⟨ba, ad⟩ := z a (by simp)
    obtain ⟨cap, lo, eq⟩ := ih a ad hi (by
      intro x hx
      exact ⟨ha x hx, (z x (List.mem_cons_of_mem _ hx)).2⟩)
    have mul := Nat.mul_le_mul_left (2*l.length) (show b+1 ≤ a from ba)
    simp only [List.length_cons, List.sum_cons]
    refine ⟨by omega, ?_, ?_⟩
    · simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at mul lo ⊢
      omega
    · intro full
      have h1 : a=b+1 := by omega
      have he := eq (by omega)
      rw [h1] at he ⊢
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at he ⊢
      omega

private theorem bounds (l : List Nat) (D : Nat) (nd : l.Nodup)
    (range : ∀ x ∈ l, 0 < x ∧ x ≤ D) :
    l.length ≤ D ∧ l.length*(l.length+1) ≤ 2*l.sum ∧
    (l.length = D → l.length*(l.length+1) = 2*l.sum) := by
  let cmp := fun x y : Nat => decide (x ≤ y)
  have pm := List.mergeSort_perm l cmp
  have le := List.pairwise_mergeSort (le := cmp)
      (by intro a b c; simp [cmp]; omega)
      (by intro a b; simp [cmp]; omega) l
  have ne := List.nodup_iff_pairwise_ne.mp (pm.nodup_iff.mpr nd)
  have lt : (l.mergeSort cmp).Pairwise (· < ·) :=
    (le.and ne).imp (by intro a b hab; simp [cmp] at hab; omega)
  have hh := sorted_bounds _ 0 D (Nat.zero_le _) lt
    (by intro x hx; exact range x (pm.mem_iff.mp hx))
  simpa only [pm.length_eq, sum_perm pm, Nat.zero_add, Nat.add_zero, Nat.mul_zero] using hh

private theorem sizes (R : List Row) :
    (R.flatMap six).length = 6*R.length ∧ (R.flatMap four).length = 4*R.length := by
  induction R with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,ih.1,ih.2]
    have a : (six x).length=6 := rfl
    have b : (four x).length=4 := rfl
    omega

private theorem identities (R : List Row) (ok : ∀ x ∈ R, ordered x) :
    (R.flatMap six).sum = 2 * total R ∧ (gaps R).sum % 2 = 0 := by
  induction R with
  | nil => simp [total,gaps]
  | cons x r ih =>
    have hx := ok x (by simp)
    obtain ⟨h1,h2⟩ := ih (by intro a ha; exact ok a (by simp [ha]))
    unfold ordered at hx
    simp only [gaps, total, List.flatMap_cons, List.sum_append, List.map_cons,
      List.sum_cons, six, four, List.sum_nil] at h1 h2 ⊢
    omega

/-- Counting, parity, and the sum-of-lengths obstruction for every family. -/
theorem lower {R : List Row} {D : Nat} (ok : Valid R D) :
    10*R.length + R.length%2 ≤ D ∧
    (6*R.length)*(6*R.length+1) ≤ 4*total R := by
  obtain ⟨shape,nd⟩ := ok
  have sa : ∀ v ∈ R.flatMap six, 0 < v ∧ v ≤ D := by
    intro v hv
    obtain ⟨x,hx,hv⟩ := List.mem_flatMap.mp hv
    have good := shape x hx
    unfold ordered at good
    simp only [six,List.mem_cons,List.not_mem_nil,or_false] at hv
    omega
  have sb : ∀ v ∈ R.flatMap four, 0 < v ∧ v ≤ D := by
    intro v hv
    obtain ⟨x,hx,hv⟩ := List.mem_flatMap.mp hv
    have good := shape x hx
    unfold ordered at good
    simp only [four,List.mem_cons,List.not_mem_nil,or_false] at hv
    omega
  have range : ∀ v ∈ gaps R, 0 < v ∧ v ≤ D := by
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · exact sa v h
    · exact sb v h
  obtain ⟨cap,_,eq⟩ := bounds _ D nd range
  have sm := (bounds _ D (List.nodup_append.mp nd).1 sa).2.1
  obtain ⟨sixsum,even⟩ := identities R (by intro x hx; exact (shape x hx).1)
  obtain ⟨s6,s4⟩ := sizes R
  have len : (gaps R).length = 10*R.length := by
    rw [gaps,List.length_append,s6,s4]; omega
  rw [s6,sixsum] at sm
  rw [len] at cap eq
  refine ⟨?_,by omega⟩
  by_cases h : 10*R.length = D
  · have e := eq h
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc 10, Nat.mul_left_comm _ 10] at e
    omega
  · omega


set_option maxRecDepth 16000
set_option maxHeartbeats 24000000
private theorem fill {a b : List Nat} (nd : a.Nodup) (len : a.length=b.length)
    (sub : a ⊆ b) : a.Perm b := by
  induction a generalizing b with
  | nil =>
    have hb : b = [] := List.length_eq_zero_iff.mp len.symm
    rw [hb]
  | cons x xs ih =>
    have pm := List.perm_cons_erase (sub (show x ∈ x :: xs by simp))
    obtain ⟨absent,nd2⟩ := List.nodup_cons.mp nd
    have rest : xs ⊆ b.erase x := by
      intro u hu
      have hh := pm.mem_iff.mp (sub (List.mem_cons_of_mem _ hu))
      rcases List.mem_cons.mp hh with eq|good
      · exact False.elim (absent (eq ▸ hu))
      · exact good
    have l := pm.length_eq
    simp only [List.length_cons] at len l
    exact (List.Perm.cons x (ih nd2 (by omega) rest)).trans pm.symm

private theorem sumRange (n : Nat) :
    2*(List.range' 1 n).sum = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_concat,List.sum_append]
    simp only [List.sum_cons,List.sum_nil,Nat.mul_one,Nat.one_mul,
      Nat.mul_add,Nat.add_mul,Nat.add_zero] at ih ⊢
    omega


/-- Five labelled marks, not necessarily sorted. -/
abbrev I := Fin 5
abbrev Vector5 := I → Int
def vec (a b c d e : Int) (i : I) : Int :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e


/-- Ten-ruler base case from Shehadeh, Kschischang, Sukmadji and Kingsford. -/
def start : List Row := [
  ⟨1, 45, 98, 100⟩,
  ⟨9, 36, 77, 96⟩,
  ⟨14, 37, 88, 95⟩,
  ⟨10, 35, 83, 94⟩,
  ⟨15, 46, 76, 93⟩,
  ⟨12, 40, 79, 92⟩,
  ⟨22, 42, 85, 91⟩,
  ⟨8, 34, 72, 90⟩,
  ⟨3, 32, 65, 89⟩,
  ⟨5, 21, 71, 75⟩]

def VBound (X : List Vector5) (h : Int) : Prop :=
    ∀ x ∈ X, ∀ i j : I, x i - x j ≤ h

def Represents (X : List Vector5) (d : Int) : Prop :=
    ∃ x ∈ X, ∃ i j : I, x i - x j = d

def Network (X : List Vector5) (a : Int) : Prop :=
    VBound X a ∧ ∀ i j : I, i ≠ j → ∀ d : Int, -a ≤ d → d ≤ a →
      ∃ x ∈ X, x i - x j = d

/-- Cartesian sum of families. -/
def layer (X Y : List Vector5) (k : Int) :=
    X.flatMap (fun x => Y.map (fun y i => x i + k*y i))

theorem layer_length (X Y : List Vector5) (k : Int) :
    (layer X Y k).length = X.length*Y.length := by
  induction X with
  | nil => simp [layer]
  | cons x xs ih =>
    unfold layer at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul]
    omega

theorem joined {X Y : List Vector5} {x y : Vector5} {k : Int} (hx : x ∈ X) (hy : y ∈ Y) :
    (fun i => x i + k * y i) ∈ layer X Y k :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem layer_bound {X Y : List Vector5} {a b : Int} (hx : VBound X a) (hy : VBound Y b)
    {k : Int} (nonneg : 0 ≤ k) : VBound (layer X Y k) (a+k*b) := by
  intro v hv i j
  obtain ⟨x,xx,H⟩ := List.mem_flatMap.mp hv
  obtain ⟨y,yy,rfl⟩ := List.mem_map.mp H
  have h1 := hx x xx i j
  have h2 := Int.mul_le_mul_of_nonneg_left (hy y yy i j) nonneg
  rw [Int.mul_sub] at h2
  dsimp
  omega

/-- A partial cover omits just the multiples of p from its target.
Only containment is needed here. Tight cardinality at the end rules out all repetitions. -/
def Covers (p : Int) (X : List Vector5) (h : Int) : Prop :=
  VBound X h ∧ ∀ d : Int, 0 < d → d ≤ h → d % p ≠ 0 → Represents X d

/-- In a grouped row the first pair precedes the center and the last pair follows it. -/
def Grouped (x : Vector5) : Prop :=
  x 0 ≤ x 2 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 2 ≤ x 4

def Near (x : Vector5) (d : Int) : Prop :=
   x 0 - x 1 = d ∨ x 1 - x 0 = d ∨ x 3 - x 4 = d ∨ x 4 - x 3 = d ∨
   x 2 - x 0 = d ∨ x 2 - x 1 = d ∨ x 3 - x 2 = d ∨ x 4 - x 2 = d

def Far (x : Vector5) (d : Int) : Prop :=
  x 3 - x 0 = d ∨ x 3 - x 1 = d ∨ x 4 - x 0 = d ∨ x 4 - x 1 = d

/-- The five groupings use every old difference in both orientations. -/
def split (x : Vector5) (h : Int) (b : I) : Vector5 :=
  vec (x (b-1)) (x (b+1)) (2*h + x b) (4*h + x (b-2)) (4*h + x (b+2))

def clusters (X : List Vector5) (h : Int) : List Vector5 :=
  X.flatMap (fun x => (List.finRange 5).map (split x h))

theorem cluster_length (X : List Vector5) (h : Int) :
    (clusters X h).length = 5*X.length := by
  induction X with
  | nil => simp [clusters]
  | cons x xs ih =>
    unfold clusters at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,
      ih,List.length_cons,Nat.mul_add];omega

theorem in_cluster {X : List Vector5} {x : Vector5} {h : Int} (hx : x ∈ X) (b : I) :
    split x h b ∈ clusters X h :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨b,List.mem_finRange b,rfl⟩⟩

private theorem shift (x : Vector5) (h : Int) (b i : I) (nh : 0 ≤ h) :
    ∃ j : I, x j ≤ split x h b i ∧ split x h b i ≤ x j + 4*h := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 :=
    (by decide : ∀ a : I, a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4) i
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact ⟨b-1,by simp [split,vec];omega⟩
  · exact ⟨b+1,by simp [split,vec];omega⟩
  · exact ⟨b,by simp [split,vec];omega⟩
  · exact ⟨b-2,by simp [split,vec];omega⟩
  · exact ⟨b+2,by simp [split,vec];omega⟩

theorem cluster_bound {X : List Vector5} {h : Int} (nh : 0 ≤ h) (bd : VBound X h) :
    VBound (clusters X h) (5*h) ∧ (∀ x ∈ clusters X h, Grouped x) := by
  constructor
  · intro p hp i j
    obtain ⟨x,hx,g⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp g
    obtain ⟨s,_,hi⟩ := shift x h b i nh
    obtain ⟨t,hj,_⟩ := shift x h b j nh
    have hst := bd x hx s t
    omega
  · intro p hp
    obtain ⟨x,hx,g⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp g
    have A := bd x hx (b-1) b
    have B := bd x hx (b+1) b
    have C := bd x hx b (b-2)
    have D := bd x hx b (b+2)
    simp only [Grouped,split,vec]
    omega


private theorem slots : ∀ i j : I, i ≠ j →
    (∃ b : I, (i=b-1 ∧ j=b+1) ∨ (i=b+1 ∧ j=b-1) ∨
              (i=b-2 ∧ j=b+2) ∨ (i=b+2 ∧ j=b-2)) ∧
    (∃ b : I, (i=b ∧ j=b-1) ∨ (i=b ∧ j=b+1) ∨
              (i=b-2 ∧ j=b) ∨ (i=b+2 ∧ j=b)) ∧
    (∃ b : I, (i=b-2 ∧ j=b-1) ∨ (i=b-2 ∧ j=b+1) ∨
              (i=b+2 ∧ j=b-1) ∨ (i=b+2 ∧ j=b+1)) := by decide +kernel

private theorem through {X : List Vector5} {d : Int} (nz : d ≠ 0) (hit : Represents X d) (h : Int) :
    (∃ x ∈ clusters X h, Near x d) ∧
    (∃ x ∈ clusters X h, Near x (2*h+d)) ∧
    (∃ x ∈ clusters X h, Far x (4*h+d)) := by
  obtain ⟨x,hx,i,j,dx⟩ := hit
  have ij : i ≠ j := by intro z;subst j;omega
  obtain ⟨⟨b,bb⟩,⟨c,cc⟩,⟨e,ee⟩⟩ := slots i j ij
  refine ⟨⟨_,in_cluster hx b,?_⟩,⟨_,in_cluster hx c,?_⟩,⟨_,in_cluster hx e,?_⟩⟩
  · simp only [Near,split,vec]
    rcases bb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · simp only [Near,split,vec]
    rcases cc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · simp only [Far,split,vec]
    rcases ee with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega


private theorem away_zero {p d : Int} (h : d % p ≠ 0) : d ≠ 0 := by
  intro z
  subst d
  exact h (Int.dvd_iff_emod_eq_zero.mp (Int.dvd_zero _))

private theorem away_step {p d h : Int} (nz : d % p ≠ 0) (hv : h % p = 0) (b : Int) :
    (d-b*h) % p ≠ 0 := by
  intro t
  have m := Int.dvd_iff_emod_eq_zero.mpr t
  have l := Int.dvd_iff_emod_eq_zero.mpr hv
  have add := Int.dvd_add m (Int.dvd_mul_of_dvd_right (b:=b) l)
  rw [Int.sub_add_cancel] at add
  exact nz (Int.dvd_iff_emod_eq_zero.mp add)

private theorem signedHit {p : Int} {X : List Vector5} {h d : Int} (cov : Covers p X h)
    (lo : -h ≤ d) (hi : d ≤ h) (nz : d % p ≠ 0) : Represents X d := by
  by_cases pos : 0 < d
  · exact cov.2 d pos hi nz
  · have nn := away_zero nz
    have dn : (-d) % p ≠ 0 := by
      intro v
      exact nz (Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mp (Int.dvd_iff_emod_eq_zero.mpr v)))
    obtain ⟨v,hv,i,j,e⟩ := cov.2 (-d) (by omega) (by omega) dn
    exact ⟨v,hv,j,i,by omega⟩

theorem hit_near {p : Int} {X : List Vector5} {h d : Int} (cov : Covers p X h)
    (hm : h % p = 0) (pos : 0 < d) (hi : d ≤ 3*h) (nz : d % p ≠ 0) :
    ∃ x ∈ clusters X h, Near x d := by
  by_cases le : d ≤ h
  · exact (through (by omega) (cov.2 d pos le nz) h).1
  · have v := signedHit (d:=d-2*h) cov (by omega) (by omega) (away_step nz hm 2)
    have eq : 2*h+(d-2*h)=d := by omega
    exact eq ▸ (through (away_zero (away_step nz hm 2)) v h).2.1

theorem hit_far {p : Int} {X : List Vector5} {h d : Int} (cov : Covers p X h)
    (hm : h % p = 0) (pos : 3*h < d) (hi : d ≤ 5*h) (nz : d % p ≠ 0) :
    ∃ x ∈ clusters X h, Far x d := by
  have v := signedHit (d:=d-4*h) cov (by omega) (by omega) (away_step nz hm 4)
  have eq : 4*h+(d-4*h)=d := by omega
  exact eq ▸ (through (away_zero (away_step nz hm 4)) v h).2.2

theorem lift_clusters {p : Int} {X : List Vector5} {h : Int} (cov : Covers p X h)
    (pos : 0 ≤ h) (hm : h % p = 0) : Covers p (clusters X h) (5*h) := by
  refine ⟨(cluster_bound pos cov.1).1,?_⟩
  intro d l t nz
  by_cases le : d ≤ 3*h
  · obtain ⟨x,hx,v⟩ := hit_near cov hm l le nz
    refine ⟨x,hx,?_⟩
    rcases v with v|v|v|v|v|v|v|v
    · exact ⟨0,1,v⟩
    · exact ⟨1,0,v⟩
    · exact ⟨3,4,v⟩
    · exact ⟨4,3,v⟩
    · exact ⟨2,0,v⟩
    · exact ⟨2,1,v⟩
    · exact ⟨3,2,v⟩
    · exact ⟨4,2,v⟩
  · obtain ⟨x,hx,v⟩ := hit_far cov hm (by omega) t nz
    refine ⟨x,hx,?_⟩
    rcases v with v|v|v|v
    · exact ⟨3,0,v⟩
    · exact ⟨3,1,v⟩
    · exact ⟨4,0,v⟩
    · exact ⟨4,1,v⟩


/-- Order the two outside pairs and translate the least mark to zero. -/
def normalize (x : Vector5) : Row :=
  let m := min (x 0) (x 1)
  ⟨(max (x 0) (x 1) - m).toNat, (x 2 - m).toNat,
    (min (x 3) (x 4) - m).toNat, (max (x 3) (x 4) - m).toNat⟩

theorem normalize_near {x : Vector5} {d : Int} (p : Grouped x) (pos : 0 < d)
    (hit : Near x d) : d.toNat ∈ six (normalize x) := by
  unfold Grouped at p
  simp only [normalize, six, List.mem_cons, List.not_mem_nil, or_false]
  rcases hit with h|h|h|h|h|h|h|h <;> omega

theorem normalize_far {x : Vector5} {d : Int} (p : Grouped x) (pos : 0 < d)
    (hit : Far x d) : d.toNat ∈ four (normalize x) := by
  unfold Grouped at p
  simp only [normalize, four, List.mem_cons, List.not_mem_nil, or_false]
  rcases hit with h|h|h|h <;> omega

/-- If all distances and all the small distances are covered then both limits
are attained. Even the ordering of the marks follows from positivity of the gaps. -/
theorem both {R : List Row}
    (near : ∀ d : Nat, 0<d → d≤6*R.length → d ∈ R.flatMap six)
    (all : ∀ d : Nat, 0<d → d≤10*R.length → d ∈ gaps R) :
    Valid R (10*R.length) ∧ 4*total R = (6*R.length)*(6*R.length+1) := by
  obtain ⟨s6,s4⟩ := sizes R
  have len : (gaps R).length = 10*R.length := by
    rw [gaps,List.length_append,s6,s4]; omega
  have p : (List.range' 1 (10*R.length)).Perm (gaps R) := by
    apply fill (List.nodup_range') (by rw [List.length_range',len])
    intro d hd
    have h := List.mem_range'_1.mp hd
    exact all d (by omega) (by omega)
  have q : (List.range' 1 (6*R.length)).Perm (R.flatMap six) := by
    apply fill (List.nodup_range') (by rw [List.length_range',s6])
    intro d hd
    have h := List.mem_range'_1.mp hd
    exact near d (by omega) (by omega)
  have good : ∀ x ∈ R, ordered x ∧ x.d ≤ 10*R.length := by
    intro x hx
    have nonzero : 0 ∉ six x := by
      intro t
      have g : 0 ∈ gaps R :=
        List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨x,hx,t⟩))
      have v := List.mem_range'_1.mp (p.mem_iff.mpr g)
      omega
    have last : x.d ∈ gaps R :=
      List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨x,hx,by simp [four]⟩))
    have upper := List.mem_range'_1.mp (p.mem_iff.mpr last)
    simp only [six,List.mem_cons,List.not_mem_nil,or_false] at nonzero
    unfold ordered
    omega
  have sm := (identities R (fun x hx => (good x hx).1)).1
  have sr := sumRange (6*R.length)
  rw [sum_perm q,sm] at sr
  exact ⟨⟨good,p.nodup_iff.mp List.nodup_range'⟩,by omega⟩


/-- The column matrix and perfect family at scale n. -/
def Realized (n : Nat) : Prop :=
    ∃ (X : List Vector5) (a : Int) (R : List Row),
      X.length = n ∧ (n : Int) = 2*a+1 ∧ 0 ≤ a ∧ Network X a ∧
      R.length = 10*n ∧
      (∀ d : Nat, 0<d → d≤60*n → d ∈ R.flatMap six) ∧
      (∀ d : Nat, 0<d → d≤100*n → d ∈ gaps R)

theorem start_ok : Realized 1 := by
  refine ⟨[fun _ => 0],0,start,rfl,rfl,by decide,⟨?_,?_⟩,rfl,?_,?_⟩
  · intro x hx i j
    rcases List.mem_singleton.mp hx with rfl
    simp
  · intro i j ij d l u
    exact ⟨fun _ => 0,List.mem_cons_self,by dsimp;omega⟩
  · have h : ∀ i : Fin 60, i.val+1 ∈ start.flatMap six := by decide +kernel
    intro d a b
    simpa only [Nat.sub_add_cancel a] using h ⟨d-1,by omega⟩
  · have h : ∀ i : Fin 100, i.val+1 ∈ gaps start := by decide +kernel
    intro d a b
    simpa only [Nat.sub_add_cancel a] using h ⟨d-1,by omega⟩

namespace Lift41

/-- The 41 columns of the difference matrix. Each is stored as a 5-tuple. -/
def digits : List Vector5 := [
  vec 16 16 16 16 0,
  vec 3 19 17 10 0,
  vec 19 3 10 17 0,
  vec 17 10 3 19 0,
  vec 10 17 19 3 0,
  vec 2 20 12 15 0,
  vec 20 2 15 12 0,
  vec 12 15 2 20 0,
  vec 15 12 20 2 0,
  vec (-1) 14 5 18 0,
  vec 14 (-1) 18 5 0,
  vec 5 18 (-1) 14 0,
  vec 18 5 14 (-1) 0,
  vec (-9) 11 7 (-4) 0,
  vec 11 (-9) (-4) 7 0,
  vec 7 (-4) (-9) 11 0,
  vec (-4) 7 11 (-9) 0,
  vec (-7) 1 13 8 0,
  vec 1 (-7) 8 13 0,
  vec 13 8 (-7) 1 0,
  vec 8 13 1 (-7) 0,
  vec (-11) 6 (-10) 9 0,
  vec 6 (-11) 9 (-10) 0,
  vec (-10) 9 (-11) 6 0,
  vec 9 (-10) 6 (-11) 0,
  vec (-17) (-3) (-6) (-16) 0,
  vec (-3) (-17) (-16) (-6) 0,
  vec (-6) (-16) (-17) (-3) 0,
  vec (-16) (-6) (-3) (-17) 0,
  vec (-20) (-19) (-8) (-2) 0,
  vec (-19) (-20) (-2) (-8) 0,
  vec (-8) (-2) (-20) (-19) 0,
  vec (-2) (-8) (-19) (-20) 0,
  vec (-18) (-14) 0 (-12) 0,
  vec (-14) (-18) (-12) 0 0,
  vec 0 (-12) (-18) (-14) 0,
  vec (-12) 0 (-14) (-18) 0,
  vec (-15) (-13) 4 (-5) 0,
  vec (-13) (-15) (-5) 4 0,
  vec 4 (-5) (-15) (-13) 0,
  vec (-5) 4 (-13) (-15) 0]

/-- The 16-ruler relative seed has 160 distances, excluding all multiples of 41. -/
def seed : List Vector5 := [
  vec 0 3 54 114 150,
  vec 0 16 78 118 153,
  vec 0 24 91 129 163,
  vec 0 8 95 127 160,
  vec 0 21 84 133 161,
  vec 0 14 80 117 148,
  vec 0 18 92 122 149,
  vec 0 4 47 132 155,
  vec 0 17 70 116 141,
  vec 0 6 58 106 113,
  vec 0 5 98 143 162,
  vec 0 1 90 146 159,
  vec 0 2 83 144 156,
  vec 0 9 88 110 130,
  vec 0 10 39 125 136,
  vec 0 15 59 109 135]

theorem digits_ok : Network digits 20 := by
  constructor
  · unfold VBound
    decide +kernel
  · have all : ∀ i j : I, i ≠ j → ∀ t : Fin 41,
      ∃ x ∈ digits, x i - x j = (t.val : Int) - 20 := by
      decide +kernel
    intro i j ij d l h
    obtain ⟨x,hx,v⟩ := all i j ij ⟨(d+20).toNat, by omega⟩
    exact ⟨x,hx,by dsimp at v; omega⟩

theorem seed_ok : VBound seed 164 ∧ ∀ d : Int, 0 < d → d ≤ 164 →
    d % 41 ≠ 0 → Represents seed d := by
  constructor
  · unfold VBound
    decide +kernel
  · have all : ∀ t : Fin 165, t.val % 41 ≠ 0 →
       ∃ x ∈ seed, ∃ i j : I, x i - x j = (t.val : Int) := by
        decide +kernel
    intro d pos lim nz
    let t : Fin 165 := ⟨d.toNat, by omega⟩
    have ht : t.val % 41 ≠ 0 := by dsimp [t]; omega
    have eq : (t.val : Int)=d := by dsimp [t];omega
    unfold Represents
    rw [← eq]
    exact all t ht

theorem base_layer {n : Nat} {X : List Vector5} {a : Int}
    (e : (n : Int) = 2*a+1) (_an : 0 ≤ a) (net : Network X a) :
    Covers 41 (layer seed X 328) (164*(n : Int)) := by
  obtain ⟨bd,supply⟩ := net
  rw [e, show (164:Int)*(2*a+1) = 164 + 328*a by omega]
  refine ⟨layer_bound seed_ok.1 bd (by decide),?_⟩
  intro d pos hi nz
  let z := d / 328
  let r := d % 328
  have eq : d = r + 328*z := by dsimp [r,z];omega
  have rn : r % 41 ≠ 0 := by
    rw [eq,show r+328*z = r+41*(8*z) by omega,Int.add_mul_emod_self_left] at nz
    exact nz
  have rr : 0 ≤ r ∧ r < 328 := by dsimp [r];omega
  by_cases h : r ≤ 164
  · obtain ⟨x,xx,i,l,v⟩ := seed_ok.2 r (by omega) h rn
    have il : i ≠ l := by intro t;subst l;omega
    obtain ⟨y,yy,w⟩ := supply i l il z (by omega) (by omega)
    exact ⟨_,joined xx yy,i,l,by omega⟩
  · have rn' : (328-r) % 41 ≠ 0 := by omega
    obtain ⟨x,xx,i,l,v⟩ := seed_ok.2 (328-r) (by omega) (by omega) rn'
    have li : l ≠ i := by intro t;subst l;omega
    obtain ⟨y,yy,w⟩ := supply l i li (z+1) (by omega) (by omega)
    exact ⟨_,joined xx yy,l,i,by omega⟩

def partialLayer (n : Nat) (X : List Vector5) : List Vector5 :=
    clusters (layer seed X 328) (164 * (n : Int))

def extension (n : Nat) (X : List Vector5) : List Row :=
    (clusters (partialLayer n X) (820 * (n : Int))).map normalize

theorem extension_length {n : Nat} {X : List Vector5} (lenX : X.length=n) : (extension n X).length = 400 * n := by
  have len : seed.length = 16 := rfl
  rw [extension,List.length_map,cluster_length,partialLayer,cluster_length,
    layer_length,len,lenX]
  omega

theorem partial_cover {n : Nat} {X : List Vector5} {a : Int}
    (e : (n:Int)=2*a+1) (an : 0≤a) (net : Network X a) : Covers 41 (partialLayer n X) (820 * (n : Int)) := by
  have nonneg := Int.natCast_nonneg n
  have t := lift_clusters (base_layer e an net) (by omega) (by omega)
  rw [show (5:Int)*(164*(n : Int)) = 820*(n : Int) by omega] at t
  exact t

theorem extension_near {n d : Nat} {X : List Vector5} {a : Int}
    (e : (n:Int)=2*a+1) (an : 0≤a) (net : Network X a) (pos : 0 < d) (hi : d ≤ 2460*n) (nz : d%41≠0) :
    d ∈ (extension n X).flatMap six := by
  have cov := partial_cover e an net
  obtain ⟨x,hx,v⟩ := hit_near (d:=(d:Int)) cov (by omega) (by omega) (by omega) (by omega)
  have g := (cluster_bound (by omega) cov.1).2 x hx
  refine List.mem_flatMap.mpr ⟨normalize x,List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
  simpa only [Int.toNat_natCast] using normalize_near g (by omega) v

theorem extension_all {n d : Nat} {X : List Vector5} {a : Int}
    (e : (n:Int)=2*a+1) (an : 0≤a) (net : Network X a) (pos : 0 < d) (hi : d ≤ 4100*n) (nz : d%41≠0) :
    d ∈ gaps (extension n X) := by
  apply List.mem_append.mpr
  by_cases small : d ≤ 2460*n
  · exact Or.inl (extension_near e an net pos small nz)
  · right
    have cov := partial_cover e an net
    obtain ⟨x,hx,v⟩ := hit_far (d:=(d:Int)) cov (by omega) (by omega) (by omega) (by omega)
    have g := (cluster_bound (by omega) cov.1).2 x hx
    refine List.mem_flatMap.mpr ⟨normalize x,List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
    simpa only [Int.toNat_natCast] using normalize_far g (by omega) v

def stretch (x : Row) : Row := ⟨41*x.a,41*x.b,41*x.c,41*x.d⟩

theorem stretch_six {R : List Row} {d : Nat} (hit : d ∈ R.flatMap six) :
    41*d ∈ (R.map stretch).flatMap six := by
  obtain ⟨x,hx,v⟩ := List.mem_flatMap.mp hit
  refine List.mem_flatMap.mpr ⟨stretch x,List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
  simp only [six,stretch,List.mem_cons,List.not_mem_nil,or_false] at v ⊢
  rcases v with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Nat.mul_sub]

theorem stretch_all {R : List Row} {d : Nat} (hit : d ∈ gaps R) :
    41*d ∈ gaps (R.map stretch) := by
  apply List.mem_append.mpr
  rcases List.mem_append.mp hit with v|v
  · exact Or.inl (stretch_six v)
  · right
    obtain ⟨x,hx,v⟩ := List.mem_flatMap.mp v
    refine List.mem_flatMap.mpr ⟨stretch x,List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
    simp only [four,stretch,List.mem_cons,List.not_mem_nil,or_false] at v ⊢
    rcases v with rfl|rfl|rfl|rfl <;> simp [Nat.mul_sub]


/-- Build the next matrix in balanced digits, then supply each missing
multiple by scaling the previous family. -/
theorem extend {n : Nat} (u : Realized n) : Realized (41*n) := by
  obtain ⟨X,a,R,lenX,e,an,net,sz,h6,h10⟩ := u
  have dl : digits.length=41 := rfl
  refine ⟨layer digits X 41,20+41*a,extension n X ++ R.map stretch,
    by rw [layer_length,dl,lenX],by rw [Int.natCast_mul];omega,by omega,
    ⟨layer_bound digits_ok.1 net.1 (by decide),?_⟩,
    by rw [List.length_append,extension_length lenX,List.length_map,sz];omega,?_,?_⟩
  · intro i l il d lo hi
    let t := (d+20)/41
    obtain ⟨x,xx,hx⟩ := digits_ok.2 i l il (d-41*t) (by dsimp [t];omega) (by dsimp [t];omega)
    obtain ⟨y,yy,hy⟩ := net.2 i l il t (by dsimp [t];omega) (by dsimp [t];omega)
    exact ⟨_,joined xx yy,by omega⟩
  · intro d a b
    rw [List.flatMap_append]
    by_cases z : d%41=0
    · have v := stretch_six (h6 (d/41) (by omega) (by omega))
      rw [show 41*(d/41)=d by omega] at v
      exact List.mem_append.mpr (.inr v)
    · exact List.mem_append.mpr (.inl (extension_near e an net a (by omega) z))
  · intro d a b
    have v : d ∈ gaps (extension n X) ∨ d ∈ gaps (R.map stretch) := by
      by_cases z : d%41=0
      · have q := stretch_all (h10 (d/41) (by omega) (by omega))
        rw [show 41*(d/41)=d by omega] at q
        exact .inr q
      · exact .inl (extension_all e an net a (by omega) z)
    simp only [gaps,List.flatMap_append,List.mem_append] at v ⊢
    rcases v with (w|w)|(w|w)
    · exact .inl (.inl w)
    · exact .inr (.inl w)
    · exact .inl (.inr w)
    · exact .inr (.inr w)

end Lift41

namespace Lift61

def digits : List Vector5 := [
  vec 23 23 23 23 0,
  vec (-5) 25 11 16 0,
  vec 25 (-5) 16 11 0,
  vec 11 16 (-5) 25 0,
  vec 16 11 25 (-5) 0,
  vec (-28) (-15) 1 (-19) 0,
  vec (-15) (-28) (-19) 1 0,
  vec 1 (-19) (-28) (-15) 0,
  vec (-19) 1 (-15) (-28) 0,
  vec (-24) (-14) 6 (-12) 0,
  vec (-14) (-24) (-12) 6 0,
  vec 6 (-12) (-24) (-14) 0,
  vec (-12) 6 (-14) (-24) 0,
  vec (-8) 19 12 14 0,
  vec 19 (-8) 14 12 0,
  vec 12 14 (-8) 19 0,
  vec 14 12 19 (-8) 0,
  vec (-4) 21 24 13 0,
  vec 21 (-4) 13 24 0,
  vec 24 13 (-4) 21 0,
  vec 13 24 21 (-4) 0,
  vec 4 18 29 28 0,
  vec 18 4 28 29 0,
  vec 29 28 4 18 0,
  vec 28 29 18 4 0,
  vec (-9) 20 5 17 0,
  vec 20 (-9) 17 5 0,
  vec 5 17 (-9) 20 0,
  vec 17 5 20 (-9) 0,
  vec (-1) 7 26 22 0,
  vec 7 (-1) 22 26 0,
  vec 26 22 (-1) 7 0,
  vec 22 26 7 (-1) 0,
  vec (-22) (-3) (-16) 8 0,
  vec (-3) (-22) 8 (-16) 0,
  vec (-16) 8 (-22) (-3) 0,
  vec 8 (-16) (-3) (-22) 0,
  vec (-26) 0 (-25) (-18) 0,
  vec 0 (-26) (-18) (-25) 0,
  vec (-25) (-18) (-26) 0 0,
  vec (-18) (-25) 0 (-26) 0,
  vec 3 9 27 30 0,
  vec 9 3 30 27 0,
  vec 27 30 3 9 0,
  vec 30 27 9 3 0,
  vec (-29) (-6) (-7) (-23) 0,
  vec (-6) (-29) (-23) (-7) 0,
  vec (-7) (-23) (-29) (-6) 0,
  vec (-23) (-7) (-6) (-29) 0,
  vec (-27) (-10) (-20) 2 0,
  vec (-10) (-27) 2 (-20) 0,
  vec (-20) 2 (-27) (-10) 0,
  vec 2 (-20) (-10) (-27) 0,
  vec (-30) (-21) (-17) (-2) 0,
  vec (-21) (-30) (-2) (-17) 0,
  vec (-17) (-2) (-30) (-21) 0,
  vec (-2) (-17) (-21) (-30) 0,
  vec (-13) 15 10 (-11) 0,
  vec 15 (-13) (-11) 10 0,
  vec 10 (-11) (-13) 15 0,
  vec (-11) 10 15 (-13) 0]

def seed : List Vector5 := [
  vec 0 22 134 174 236,
  vec 0 30 109 185 237,
  vec 0 27 130 190 243,
  vec 0 4 145 182 232,
  vec 0 23 123 191 240,
  vec 0 5 98 184 231,
  vec 0 31 88 160 203,
  vec 0 28 84 176 220,
  vec 0 6 131 202 241,
  vec 0 24 78 175 221,
  vec 0 11 135 204 230,
  vec 0 25 73 205 234,
  vec 0 10 114 177 210,
  vec 0 17 75 181 215,
  vec 0 15 142 201 233,
  vec 0 19 70 169 189,
  vec 0 21 139 194 229,
  vec 0 8 74 157 195,
  vec 0 3 45 156 165,
  vec 0 7 89 154 166,
  vec 0 1 138 223 239,
  vec 0 2 146 213 227,
  vec 0 13 107 171 212,
  vec 0 18 126 206 242]

theorem digits_ok : Network digits 30 := by
  constructor
  · unfold VBound
    decide +kernel
  · have all : ∀ i j : I, i ≠ j → ∀ t : Fin 61,
      ∃ x ∈ digits, x i - x j = (t.val : Int) - 30 := by
      decide +kernel
    intro i j ij d l h
    obtain ⟨x,hx,v⟩ := all i j ij ⟨(d+30).toNat, by omega⟩
    exact ⟨x,hx,by dsimp at v; omega⟩

theorem seed_ok : VBound seed 244 ∧ ∀ d : Int, 0 < d → d ≤ 244 →
    d % 61 ≠ 0 → Represents seed d := by
  constructor
  · unfold VBound
    decide +kernel
  · have all : ∀ t : Fin 245, t.val % 61 ≠ 0 →
       ∃ x ∈ seed, ∃ i j : I, x i - x j = (t.val : Int) := by
        decide +kernel
    intro d pos lim nz
    let t : Fin 245 := ⟨d.toNat, by omega⟩
    have ht : t.val % 61 ≠ 0 := by dsimp [t]; omega
    have eq : (t.val : Int)=d := by dsimp [t];omega
    unfold Represents
    rw [← eq]
    exact all t ht

theorem base_layer {n : Nat} {X : List Vector5} {a : Int}
    (e : (n : Int) = 2*a+1) (_an : 0 ≤ a) (net : Network X a) :
    Covers 61 (layer seed X 488) (244*(n : Int)) := by
  obtain ⟨bd,supply⟩ := net
  rw [e, show (244:Int)*(2*a+1) = 244 + 488*a by omega]
  refine ⟨layer_bound seed_ok.1 bd (by decide),?_⟩
  intro d pos hi nz
  let z := d / 488
  let r := d % 488
  have eq : d = r + 488*z := by dsimp [r,z];omega
  have rn : r % 61 ≠ 0 := by
    rw [eq,show r+488*z = r+61*(8*z) by omega,Int.add_mul_emod_self_left] at nz
    exact nz
  have rr : 0 ≤ r ∧ r < 488 := by dsimp [r];omega
  by_cases h : r ≤ 244
  · obtain ⟨x,xx,i,l,v⟩ := seed_ok.2 r (by omega) h rn
    have il : i ≠ l := by intro t;subst l;omega
    obtain ⟨y,yy,w⟩ := supply i l il z (by omega) (by omega)
    exact ⟨_,joined xx yy,i,l,by omega⟩
  · have rn' : (488-r) % 61 ≠ 0 := by omega
    obtain ⟨x,xx,i,l,v⟩ := seed_ok.2 (488-r) (by omega) (by omega) rn'
    have li : l ≠ i := by intro t;subst l;omega
    obtain ⟨y,yy,w⟩ := supply l i li (z+1) (by omega) (by omega)
    exact ⟨_,joined xx yy,l,i,by omega⟩

def partialLayer (n : Nat) (X : List Vector5) : List Vector5 :=
    clusters (layer seed X 488) (244 * (n : Int))

def extension (n : Nat) (X : List Vector5) : List Row :=
    (clusters (partialLayer n X) (1220 * (n : Int))).map normalize

theorem extension_length {n : Nat} {X : List Vector5} (lenX : X.length=n) : (extension n X).length = 600 * n := by
  have len : seed.length = 24 := rfl
  rw [extension,List.length_map,cluster_length,partialLayer,cluster_length,
    layer_length,len,lenX]
  omega

theorem partial_cover {n : Nat} {X : List Vector5} {a : Int}
    (e : (n:Int)=2*a+1) (an : 0≤a) (net : Network X a) : Covers 61 (partialLayer n X) (1220 * (n : Int)) := by
  have nonneg := Int.natCast_nonneg n
  have t := lift_clusters (base_layer e an net) (by omega) (by omega)
  rw [show (5:Int)*(244*(n : Int)) = 1220*(n : Int) by omega] at t
  exact t

theorem extension_near {n d : Nat} {X : List Vector5} {a : Int}
    (e : (n:Int)=2*a+1) (an : 0≤a) (net : Network X a) (pos : 0 < d) (hi : d ≤ 3660*n) (nz : d%61≠0) :
    d ∈ (extension n X).flatMap six := by
  have cov := partial_cover e an net
  obtain ⟨x,hx,v⟩ := hit_near (d:=(d:Int)) cov (by omega) (by omega) (by omega) (by omega)
  have g := (cluster_bound (by omega) cov.1).2 x hx
  refine List.mem_flatMap.mpr ⟨normalize x,List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
  simpa only [Int.toNat_natCast] using normalize_near g (by omega) v

theorem extension_all {n d : Nat} {X : List Vector5} {a : Int}
    (e : (n:Int)=2*a+1) (an : 0≤a) (net : Network X a) (pos : 0 < d) (hi : d ≤ 6100*n) (nz : d%61≠0) :
    d ∈ gaps (extension n X) := by
  apply List.mem_append.mpr
  by_cases small : d ≤ 3660*n
  · exact Or.inl (extension_near e an net pos small nz)
  · right
    have cov := partial_cover e an net
    obtain ⟨x,hx,v⟩ := hit_far (d:=(d:Int)) cov (by omega) (by omega) (by omega) (by omega)
    have g := (cluster_bound (by omega) cov.1).2 x hx
    refine List.mem_flatMap.mpr ⟨normalize x,List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
    simpa only [Int.toNat_natCast] using normalize_far g (by omega) v

def stretch (x : Row) : Row := ⟨61*x.a,61*x.b,61*x.c,61*x.d⟩

theorem stretch_six {R : List Row} {d : Nat} (hit : d ∈ R.flatMap six) :
    61*d ∈ (R.map stretch).flatMap six := by
  obtain ⟨x,hx,v⟩ := List.mem_flatMap.mp hit
  refine List.mem_flatMap.mpr ⟨stretch x,List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
  simp only [six,stretch,List.mem_cons,List.not_mem_nil,or_false] at v ⊢
  rcases v with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Nat.mul_sub]

theorem stretch_all {R : List Row} {d : Nat} (hit : d ∈ gaps R) :
    61*d ∈ gaps (R.map stretch) := by
  apply List.mem_append.mpr
  rcases List.mem_append.mp hit with v|v
  · exact Or.inl (stretch_six v)
  · right
    obtain ⟨x,hx,v⟩ := List.mem_flatMap.mp v
    refine List.mem_flatMap.mpr ⟨stretch x,List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
    simp only [four,stretch,List.mem_cons,List.not_mem_nil,or_false] at v ⊢
    rcases v with rfl|rfl|rfl|rfl <;> simp [Nat.mul_sub]


/-- Build the next matrix in balanced digits, then supply each missing
multiple by scaling the previous family. -/
theorem extend {n : Nat} (u : Realized n) : Realized (61*n) := by
  obtain ⟨X,a,R,lenX,e,an,net,sz,h6,h10⟩ := u
  have dl : digits.length=61 := rfl
  refine ⟨layer digits X 61,30+61*a,extension n X ++ R.map stretch,
    by rw [layer_length,dl,lenX],by rw [Int.natCast_mul];omega,by omega,
    ⟨layer_bound digits_ok.1 net.1 (by decide),?_⟩,
    by rw [List.length_append,extension_length lenX,List.length_map,sz];omega,?_,?_⟩
  · intro i l il d lo hi
    let t := (d+30)/61
    obtain ⟨x,xx,hx⟩ := digits_ok.2 i l il (d-61*t) (by dsimp [t];omega) (by dsimp [t];omega)
    obtain ⟨y,yy,hy⟩ := net.2 i l il t (by dsimp [t];omega) (by dsimp [t];omega)
    exact ⟨_,joined xx yy,by omega⟩
  · intro d a b
    rw [List.flatMap_append]
    by_cases z : d%61=0
    · have v := stretch_six (h6 (d/61) (by omega) (by omega))
      rw [show 61*(d/61)=d by omega] at v
      exact List.mem_append.mpr (.inr v)
    · exact List.mem_append.mpr (.inl (extension_near e an net a (by omega) z))
  · intro d a b
    have v : d ∈ gaps (extension n X) ∨ d ∈ gaps (R.map stretch) := by
      by_cases z : d%61=0
      · have q := stretch_all (h10 (d/61) (by omega) (by omega))
        rw [show 61*(d/61)=d by omega] at q
        exact .inr q
      · exact .inl (extension_all e an net a (by omega) z)
    simp only [gaps,List.flatMap_append,List.mem_append] at v ⊢
    rcases v with (w|w)|(w|w)
    · exact .inl (.inl w)
    · exact .inr (.inl w)
    · exact .inl (.inr w)
    · exact .inr (.inr w)

end Lift61

theorem mixed (a b : Nat) : Realized (41^a * 61^b) := by
  induction a with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    induction b with
    | zero => exact start_ok
    | succ b ih =>
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Lift61.extend ih
  | succ a ih =>
    rw [Nat.pow_succ,Nat.mul_comm (41^a) 41,Nat.mul_assoc]
    exact Lift41.extend ih

/-- Exact simultaneous optima for the whole two-parameter family. -/
theorem simultaneous (a b : Nat) :
    ∃ R : List Row,
      R.length = 10*(41^a * 61^b) ∧ Valid R (10*R.length) ∧
      2*total R = 18*R.length*R.length + 3*R.length ∧
      ∀ (other : List Row) (D : Nat), other.length = R.length → Valid other D →
        10*R.length ≤ D ∧ total R ≤ total other := by
  obtain ⟨_,_,R,_,_,_,_,len,small,all⟩ := mixed a b
  have pp := both (R:=R)
    (fun d p h => small d p (by rw [len] at h;omega))
    (fun d p h => all d p (by rw [len] at h;omega))
  refine ⟨R,len,pp.1,?_,?_⟩
  · have v := pp.2
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm R.length 6] at v ⊢
    omega
  · intro other D size ok
    have lo := lower ok
    rw [size,← pp.2] at lo
    omega

#print axioms simultaneous
end MixedFive
