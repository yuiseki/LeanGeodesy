# Which tile does this point belong to?

For readers with no background in maps, mathematics or programming.
[日本語](for-everyone.ja.md) · [For web map and GIS developers](for-map-developers.md)

## In short

A map on the web is a mosaic of small squares. The documents that describe these
squares leave a few small questions open, such as who owns a point that lies
exactly on the line between two squares. Different programs answer them
differently. We wrote these questions down precisely, had a computer check our
reasoning, and then found several of the effects in real map software.

This does not mean that the map on your phone is wrong. The effects need a point
in an exact spot or a very small or thin shape, and are usually too small to see.

## A map is a mosaic

When you zoom and drag a map on a screen, your device does not load the whole
world. It loads small squares, called tiles, and lays them side by side. Every
place on Earth has to be in one of them.

That sounds simple. Two things make it less simple.

## 1. Who owns the line?

Think of a chessboard, and put a grain of sand exactly on the line between two
squares. Which square is it in? You could say the left one, the right one, both
or neither. Any choice may be fine, but everyone has to make the same one.

In web maps they do not. We asked two widely used programs for the tile of a
point at longitude 0, on the equator. They named two different tiles.

If two programs disagree, one may store a point in a tile where the other does
not look for it.

The ends of the world are harder still. Going west or east from London, you
reach the same line at 180 degrees, so one line has two names. And at the North
Pole every longitude is the same place. In two programs for a kind of tile that
gives every tile the same area, the North Pole falls into four different tiles,
depending on which longitude you happen to write down.

## 2. Points are moved a little

To keep tiles small, the corners of every shape are moved to the nearest point
of a fine grid, as if you could only draw on the dots of dotted paper. Each
corner moves by very little. But a very small or very thin shape can change its
nature.

![Left: a thin green shape with a hole. Right: on the grid, the shape has become a line and the hole a solid triangle.](hole-becomes-land.svg)

On the left is a thin piece of land with a lake in it. On the right, its corners
have moved to the dots. The land has become a line, with no area at all. The lake
still has an area. A program that reads this may take the lake for land, and we
saw two programs do so.

## 3. The obvious repair is not always safe

A natural repair is to throw away shapes that were spoiled in this way. We first
thought that this would be enough. It is not.

![Left: four areas fill a rectangle. Right: after moving the corners and dropping the thin area, a gap is left.](gap-after-dropping.svg)

On the left, four areas fill a rectangle without gaps. On the right, the corners
have moved to the grid. The thin orange area now crosses itself. If it is thrown
away, the red triangle belongs to nobody: there is a hole in the map.

We could prove two things:

- if every area is a triangle, the repair never leaves a gap;
- with four corners it can, and the picture shows an example.

Two independent reviewers, both AI agents, each found a counterexample to our
first idea. The one in the picture comes from one of them.

## What "proved" means here

We wrote the statements in Lean, a language in which a computer checks every step
of a mathematical argument. If a step is missing, the computer refuses it. So we
do not rely on having looked at many examples and seen nothing go wrong.

But a proof is only about the statement that was written down. It shows that a
rule has a certain effect. Whether a particular program follows that rule has to
be tried out, and we did that separately.

## What we do not say

- We do not say that the maps you use are broken.
- We do not say that all of this is new. Specialists have known for a long time
  that borders and rounding cause trouble.
- We have not measured how often it happens in maps that are in use.

What we add is a connection: the text of the specifications, a checked proof of
what follows from it, and the behaviour of real programs, side by side.

## Why it matters

Maps are read by more and more programs, not only by people. A person overlooks a
missing sliver. A program that counts, measures or searches does not. A question
that a specification settles in one sentence does not have to be found again as
a bug in every program.
